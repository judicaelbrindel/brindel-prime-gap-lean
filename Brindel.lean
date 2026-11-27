/-
Partial formalization of Judicael Brindel's square-to-preceding-prime gap paper.
Target: Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
With Lean/Elan installed, place this file together with the supplied lakefile.toml,
lean-toolchain and lake-manifest.json. From that directory run:
  lake exe cache get
  lake env lean Brindel.lean
Alternatively, `lake build` builds the Brindel library after retrieving the cache.
The coefficient-four assertion is DEFINED, not assumed or proved.
The four-billion computation and the probabilistic model are not formalized here.
-/
module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

public section

namespace Brindel

/-- The greatest prime strictly below `(n+1)^2`; the fallback outside the
paper's domain is zero if the defining finite set is empty. -/
def precedingPrime (n : ℕ) : ℕ := Nat.findGreatest Nat.Prime ((n + 1)^2 - 1)

/-- The downward gap from the square. All substantive results assume `2 ≤ n`. -/
def gap (n : ℕ) : ℕ := (n + 1)^2 - precedingPrime n

theorem precedingPrime_ge_seven {n : ℕ} (hn : 2 ≤ n) : 7 ≤ precedingPrime n := by
  apply Nat.le_findGreatest
  · have : 9 ≤ (n + 1)^2 := by nlinarith
    omega
  · norm_num

theorem precedingPrime_prime {n : ℕ} (hn : 2 ≤ n) : Nat.Prime (precedingPrime n) := by
  apply Nat.findGreatest_spec (m := 7)
  · have : 9 ≤ (n + 1)^2 := by nlinarith
    omega
  · norm_num

theorem precedingPrime_lt_square {n : ℕ} (hn : 2 ≤ n) : precedingPrime n < (n + 1)^2 := by
  have h := Nat.findGreatest_le (P := Nat.Prime) ((n + 1)^2 - 1)
  change precedingPrime n ≤ (n + 1)^2 - 1 at h
  have : 0 < (n + 1)^2 := by positivity
  omega

theorem le_precedingPrime {n q : ℕ} (hq : Nat.Prime q) (hqlt : q < (n + 1)^2) :
    q ≤ precedingPrime n := by
  apply Nat.le_findGreatest (hm := hq)
  omega

theorem gap_add_prime {n : ℕ} (hn : 2 ≤ n) : gap n + precedingPrime n = (n + 1)^2 := by
  exact Nat.sub_add_cancel (precedingPrime_lt_square hn).le

theorem gap_parity {n : ℕ} (hn : 2 ≤ n) : gap n % 2 = n % 2 := by
  have hprime := precedingPrime_prime hn
  have hseven := precedingPrime_ge_seven hn
  have hp : precedingPrime n % 2 = 1 := by
    rcases hprime.eq_two_or_odd with h | h
    · omega
    · exact h
  have heq := congrArg (fun x : ℕ => x % 2) (gap_add_prime hn)
  rw [Nat.add_mod, Nat.pow_mod, hp] at heq
  have hmod := Nat.mod_lt n (by decide : 0 < 2)
  have hgap := Nat.mod_lt (gap n) (by decide : 0 < 2)
  interval_cases h : n % 2 <;> simp [Nat.add_mod, h] at heq ⊢ <;> omega

/-- Integer subtraction is used so that negative signed differences are retained. -/
theorem consecutive_signed_difference_odd {n : ℕ} (hn : 2 ≤ n) :
    ((gap (n + 1) : ℤ) - (gap n : ℤ)) % 2 = 1 := by
  have h₀ := gap_parity hn
  have h₁ := gap_parity (n := n + 1) (by omega)
  omega

theorem precedingPrime_mod_six {n : ℕ} (hn : 2 ≤ n) :
    precedingPrime n % 6 = 1 ∨ precedingPrime n % 6 = 5 := by
  have hp := precedingPrime_prime hn
  have hs := precedingPrime_ge_seven hn
  have h₂ : precedingPrime n % 2 ≠ 0 := by
    intro h
    have hd := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h)
    omega
  have h₃ : precedingPrime n % 3 ≠ 0 := by
    intro h
    have hd := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  omega

/-- Necessary residue conditions only; no assertion that either class is attained. -/
theorem gap_mod_six_table {n : ℕ} (hn : 2 ≤ n) :
    (((n + 1) % 6 = 0) → (gap n % 6 = 1 ∨ gap n % 6 = 5)) ∧
    (((n + 1) % 6 = 1) → (gap n % 6 = 0 ∨ gap n % 6 = 2)) ∧
    (((n + 1) % 6 = 2) → (gap n % 6 = 3 ∨ gap n % 6 = 5)) ∧
    (((n + 1) % 6 = 3) → (gap n % 6 = 2 ∨ gap n % 6 = 4)) ∧
    (((n + 1) % 6 = 4) → (gap n % 6 = 3 ∨ gap n % 6 = 5)) ∧
    (((n + 1) % 6 = 5) → (gap n % 6 = 0 ∨ gap n % 6 = 2)) := by
  have hp := precedingPrime_mod_six hn
  have hg := Nat.mod_lt (gap n) (by decide : 0 < 6)
  have heq := congrArg (fun x : ℕ => x % 6) (gap_add_prime hn)
  rw [Nat.add_mod, Nat.pow_mod] at heq
  have hm := Nat.mod_lt (n + 1) (by decide : 0 < 6)
  interval_cases (n + 1) % 6 <;> simp at heq ⊢ <;> omega

/-- No nonnegative perfect square is a gap. The boundary case uses Bertrand. -/
theorem gap_not_square {n : ℕ} (hn : 2 ≤ n) (j : ℕ) : gap n ≠ j^2 := by
  intro hsq
  let m := n + 1
  let p := precedingPrime n
  have hm : 3 ≤ m := by dsimp [m]; omega
  have hp : Nat.Prime p := precedingPrime_prime hn
  have hp7 : 7 ≤ p := precedingPrime_ge_seven hn
  have heq : j^2 + p = m^2 := by simpa [m, p, hsq] using gap_add_prime hn
  have hj : j < m := by nlinarith
  have hsub : m - j + j = m := Nat.sub_add_cancel hj.le
  have hfac : (m - j) * (m + j) = p := by nlinarith
  have hdiv : m - j ∣ p := ⟨m + j, hfac.symm⟩
  have hleft : m - j = 1 := by
    rcases hp.eq_one_or_self_of_dvd (m - j) hdiv with h | h
    · exact h
    · have : 3 ≤ m + j := by omega
      nlinarith
  have hpval : p = 2 * m - 1 := by
    have hjval : j + 1 = m := by omega
    have ht : 2 * m - 1 + 1 = 2 * m := by omega
    nlinarith
  have hm4 : 4 ≤ m := by omega
  obtain ⟨q, hq, hqlo, hqhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * m - 1) (by omega)
  have hqbound : q < (n + 1)^2 := by
    have hs : 2 * m - 1 + 1 = 2 * m := by omega
    have hpos : 0 ≤ (m - 4)^2 := Nat.zero_le _
    have hm₄ : m - 4 + 4 = m := by omega
    change q < m^2
    nlinarith
  have hmax : q ≤ p := le_precedingPrime hq hqbound
  omega

/-- An open assertion, deliberately not introduced as an axiom or theorem. -/
def CoefficientFourConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → (gap n : ℝ) < 4 * (Real.log ((n + 1 : ℕ) : ℝ))^2

/-- Recursive Lucas/Pratt certificate. No Miller--Rabin assumption is used here. -/
theorem counterexample_prime : Nat.Prime 339822101710119311 := by
  primality (cert := .witnesses [
    .lucas { root := 19, primeFactors := [2, 5, 239, 739, 192401867111] },
    .lucas { root := 11, primeFactors := [2, 5, 23, 991, 844127] },
    .lucas { root := 5, primeFactors := [2, 422063] },
    .lucas { root := 5, primeFactors := [2, 281, 751] }])

/-- Entry `i` is a proper divisor of `339822101710119311 + i + 1`.
The generator of the witnesses is not trusted: the following theorem checks
all entries by reduction in Lean's kernel. A divisor need not itself be prime. -/
private def intermediateDivisors : Array ℕ := #[
  2, 355080091, 2, 3, 2, 17, 2, 271, 2, 3, 2, 563, 2, 5,
  2, 3, 2, 7, 2, 4153, 2, 3, 2, 5, 2, 557, 2, 3,
  2, 7333741, 2, 7, 2, 3, 2, 11, 2, 1499, 2, 3, 2, 13,
  2, 5, 2, 3, 2, 34217, 2, 157, 2, 3, 2, 5, 2, 103,
  2, 3, 2, 7, 2, 41, 2, 3, 2, 43, 2, 13, 2, 3,
  2, 31, 2, 5, 2, 3, 2, 23497729, 2, 11, 2, 3, 2, 5,
  2, 2119189, 2, 3, 2, 83, 2, 883, 2, 3, 2, 127, 2, 19,
  2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 1237, 2, 3,
  2, 5, 2, 7, 2, 3, 2, 13, 2, 53, 2, 3, 2, 227,
  2, 5581, 2, 3, 2, 4221281, 2, 5, 2, 3, 2, 6857, 2, 241,
  2, 3, 2, 5, 2, 11, 2, 3, 2, 61, 2, 43, 2, 3,
  2, 22003, 2, 7, 2, 3, 2, 107, 2, 5, 2, 3, 2, 11,
  2, 11311, 2, 3, 2, 5, 2, 17, 2, 3, 2, 73, 2, 165049,
  2, 3, 2, 7, 2, 37, 2, 3, 2, 97, 2, 5, 2, 3,
  2, 13, 2, 7, 2, 3, 2, 5, 2, 15741811, 2, 3, 2, 17,
  2, 11, 2, 3, 2, 92893, 2, 29, 2, 3, 2, 6226349, 2, 5,
  2, 3, 2, 7, 2, 71, 2, 3, 2, 5, 2, 431, 2, 3,
  2, 47, 2, 7, 2, 3, 2, 499, 2, 233, 2, 3, 2, 40429,
  2, 5, 2, 3, 2, 23, 2, 59, 2, 3, 2, 5, 2, 5843989,
  2, 3, 2, 7, 2, 61, 2, 3, 2, 13, 2, 11, 2, 3,
  2, 15061, 2, 5, 2, 3, 2, 19, 2, 1223, 2, 3, 2, 5,
  2, 223, 2, 3, 2, 11, 2, 13, 2, 3, 2, 2857, 2, 41,
  2, 3, 2, 7, 2, 5, 2, 3, 2, 331, 2, 31, 2, 3,
  2, 5, 2, 7, 2, 3, 2, 199, 2, 139, 2, 3, 2, 37,
  2, 3943, 2, 3, 2, 137209, 2, 5, 2, 3, 2, 10789, 2, 23,
  2, 3, 2, 5, 2, 3137, 2, 3, 2, 3635923, 2, 67, 2, 3,
  2, 11, 2, 7, 2, 3, 2, 71, 2, 5, 2, 3, 2, 59,
  2, 13, 2, 3, 2, 5, 2, 97, 2, 3, 2, 41, 2, 29,
  2, 3, 2, 7, 2, 1483, 2, 3, 2, 19, 2, 5, 2, 3,
  2, 179, 2, 7, 2, 3, 2, 5, 2, 89100013, 2, 3, 2, 101,
  2, 83, 2, 3, 2, 60727, 2, 47, 2, 3, 2, 11, 2, 5,
  2, 3, 2, 7, 2, 19, 2, 3, 2, 5, 2, 87323651, 2, 3,
  2, 29, 2, 7, 2, 3, 2, 100591, 2, 13, 2, 3, 2, 1423,
  2, 5, 2, 3, 2, 103, 2, 79, 2, 3, 2, 5, 2, 11,
  2, 3, 2, 7, 2, 17, 2, 3, 2, 138041, 2, 23, 2, 3,
  2, 5101, 2, 5, 2, 3, 2, 11, 2, 13829, 2, 3, 2, 5,
  2, 31, 2, 3, 2, 13, 2, 2687, 2, 3, 2, 17, 2, 263,
  2, 3, 2, 7, 2, 5, 2, 3, 2, 97379, 2, 1249, 2, 3,
  2, 5, 2, 7, 2, 3, 2, 89, 2, 11, 2, 3, 2, 53,
  2, 701, 2, 3, 2, 498220339, 2, 5, 2, 3, 2, 37, 2, 1361,
  2, 3, 2, 5, 2, 29, 2, 3, 2, 822389, 2, 8055143, 2, 3,
  2, 3023, 2, 7, 2, 3, 2, 43, 2, 5, 2, 3, 2, 13,
  2, 107, 2, 3, 2, 5, 2, 39519607, 2, 3, 2, 2969, 2, 197,
  2, 3, 2, 7, 2, 11, 2, 3, 2, 1301, 2, 5, 2, 3,
  2, 17, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2, 11,
  2, 37, 2, 3, 2, 41, 2, 61, 2, 3, 2, 401, 2, 5,
  2, 3, 2, 7, 2, 193, 2, 3, 2, 5, 2, 71, 2, 3,
  2, 283, 2, 7, 2, 3, 2, 13, 2, 19, 2, 3, 2, 23,
  2, 5, 2, 3, 2, 157, 2, 733, 2, 3, 2, 5, 2, 17,
  2, 3, 2, 7, 2, 13, 2, 3, 2, 11, 2, 2557, 2, 3,
  2, 1193, 2, 5, 2, 3, 2, 19802309, 2, 47, 2, 3, 2, 5,
  2, 109, 2, 3, 2, 17, 2, 209189, 2, 3, 2, 509, 2, 199,
  2, 3, 2, 7, 2, 5, 2, 3, 2, 569, 2, 11, 2, 3,
  2, 5, 2, 7, 2, 3, 2, 274316149, 2, 433, 2, 3, 2, 10949,
  2, 53, 2, 3, 2, 11, 2, 5, 2, 3, 2, 167, 2, 13,
  2, 3, 2, 5, 2, 997, 2, 3, 2, 37, 2, 19, 2, 3,
  2, 79, 2, 7, 2, 3, 2, 547099837, 2, 5, 2, 3, 2, 29,
  2, 41, 2, 3, 2, 5, 2, 11, 2, 3, 2, 23, 2, 106397,
  2, 3, 2, 7, 2]

private theorem intermediate_divisors_checked :
    ∀ i : Fin 817,
      let d := intermediateDivisors[i.val]!
      1 < d ∧ d < 339822101710119311 + i.val + 1 ∧
        (339822101710119311 + i.val + 1) % d = 0 := by
  decide +kernel

/-- Every one of the 817 integers between the candidate and the square is composite. -/
theorem intermediate_not_prime (i : Fin 817) :
    ¬ Nat.Prime (339822101710119311 + i.val + 1) := by
  obtain ⟨h₁, h₂, h₃⟩ := intermediate_divisors_checked i
  intro hp
  have hd := hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h₃)
  omega

/-- Exact real inequality: no floating-point arithmetic or numerical oracle. -/
theorem exact_logarithmic_bound :
    2 * (Real.log (582942623 : ℝ))^2 < 818 := by
  have hsum : (582942623 : ℝ) <
      ∑ i ∈ Finset.range 65, ((101 : ℝ) / 5)^i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hexp : (582942623 : ℝ) < Real.exp ((101 : ℝ) / 5) :=
    hsum.trans_le (Real.sum_le_exp_of_nonneg (by norm_num) 65)
  have hlog : Real.log (582942623 : ℝ) < (101 : ℝ) / 5 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
  have hnonneg : 0 ≤ Real.log (582942623 : ℝ) := Real.log_nonneg (by norm_num)
  have hsquare : (Real.log (582942623 : ℝ))^2 < ((101 : ℝ) / 5)^2 :=
    (sq_lt_sq₀ hnonneg (by norm_num)).mpr hlog
  nlinarith

/-- General bridge from a prime and a nearestness certificate to the definition. -/
theorem precedingPrime_eq_of_certificate {n p : ℕ} (hn : 2 ≤ n)
    (hp : Nat.Prime p) (hlt : p < (n + 1)^2)
    (hne : ∀ q : ℕ, p < q → q < (n + 1)^2 → ¬ Nat.Prime q) :
    precedingPrime n = p := by
  have hlo := le_precedingPrime hp hlt
  apply le_antisymm ?_ hlo
  by_contra h
  have hgt : p < precedingPrime n := by omega
  exact hne _ hgt (precedingPrime_lt_square hn) (precedingPrime_prime hn)

/-- The certified prime is exactly the preceding prime, not merely a prime below the square. -/
theorem counterexample_precedingPrime :
    precedingPrime 582942622 = 339822101710119311 := by
  apply precedingPrime_eq_of_certificate (by norm_num) counterexample_prime (by norm_num)
  intro q hlo hhi
  norm_num at hhi
  let i : Fin 817 := ⟨q - 339822101710119311 - 1, by omega⟩
  have heq : 339822101710119311 + i.val + 1 = q := by dsimp [i]; omega
  have hcomp := intermediate_not_prime i
  rwa [heq] at hcomp

theorem counterexample_gap : gap 582942622 = 818 := by
  rw [gap, counterexample_precedingPrime]
  norm_num

/-- A strict violation of the old coefficient-two bound for the paper's actual gap. -/
theorem counterexample_violation :
    2 * (Real.log ((582942622 + 1 : ℕ) : ℝ))^2 < (gap 582942622 : ℝ) := by
  rw [counterexample_gap]
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  exact exact_logarithmic_bound

/-- Formal refutation of the universal assertion in versions 1 and 2. -/
theorem coefficientTwo_refuted :
    ¬ (∀ n : ℕ, 2 ≤ n → (gap n : ℝ) < 2 * (Real.log ((n + 1 : ℕ) : ℝ))^2) := by
  intro h
  exact (not_lt_of_ge counterexample_violation.le) (h 582942622 (by decide))

-- These checks report only standard Lean/Mathlib logical axioms; in particular,
-- there must be no `sorryAx` or `Lean.ofReduceBool` dependency.
#print axioms gap_parity
#print axioms consecutive_signed_difference_odd
#print axioms gap_mod_six_table
#print axioms gap_not_square
#print axioms counterexample_prime
#print axioms intermediate_not_prime
#print axioms exact_logarithmic_bound
#print axioms counterexample_gap
#print axioms coefficientTwo_refuted

end Brindel
