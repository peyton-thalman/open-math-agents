import OMAReductions.R_Erdos67_erdos_67_R1_H1_R1_H1_R1
import Mathlib

/-!
# Proof of `Erdos67.erdos_67.R1.H1.R1.H1.R1.H2` (minor arcs)

For every 1-bounded completely multiplicative `g`, every `α` within `W/(qH)` of a reduced fraction
`a/q` with `W < q ≤ H/W` (`W = (log H)^(3/2)`), the short exponential sums
`∑_{j ≤ H} g(n+j) e(αj)` are `≤ εH` on average over `n ∈ [Y, 2Y)`, for `H` and then `Y` large.

The proof is elementary (Kátai–Bourgain–Sarnak–Ziegler style, in short intervals):
1. Turán–Kubilius in each interval `(n, n+H]` for a fixed finite set of primes `P` with
   `∑_{p ∈ P} 1/p ≥ 80/ε²` (divergence of `∑ 1/p`), replacing `g(m)` by `(1/L)∑_{p ∣ m} g(p)g(m/p)`.
2. Duality: unimodular weights `θ_n` turn `∑_n |·|` into a bilinear form in `(p, m)` twisted by
   the dual weight `Θ(x) = ∑_{n < x ≤ n+H} θ_n`, which is bounded by `H` and `2`-Lipschitz.
3. On each dyadic range of primes: Cauchy–Schwarz in `m`, blocks of length `B ≍ δH/P` on which `Θ`
   is nearly constant, and the geometric-series bound `≤ q` for `∑_m e(α(p-p')m)`, `p ≠ p'`,
   using `|e(αh) - 1| ≥ 2/q` for `0 < |h| < q` (the residue `ah mod q` is nonzero).
No sieve or prime-number-theorem input is needed.
-/

open Finset

namespace Erdos67MinorArcs

/-! ## Counting multiples in a short interval -/

lemma count_dvd_Ioc (n H d : ℕ) (hd : 0 < d) :
    ((Ioc n (n + H)).filter (fun m => d ∣ m)).card = (n + H) / d - n / d := by
  have h1 := Nat.Ioc_filter_dvd_card_eq_div (n + H) d
  have h2 := Nat.Ioc_filter_dvd_card_eq_div n d
  have hsub : (Ioc 0 n).filter (fun m => d ∣ m) ⊆ (Ioc 0 (n + H)).filter (fun m => d ∣ m) := by
    intro m hm; simp only [Finset.mem_filter, Finset.mem_Ioc] at hm ⊢; omega
  have heq : (Ioc n (n + H)).filter (fun m => d ∣ m) =
      (Ioc 0 (n + H)).filter (fun m => d ∣ m) \ (Ioc 0 n).filter (fun m => d ∣ m) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff]; omega
  rw [heq, Finset.card_sdiff_of_subset hsub, h1, h2]

lemma count_dvd_bounds (n H d : ℕ) (hd : 0 < d) :
    (H : ℝ) / d - 1 ≤ (((Ioc n (n + H)).filter (fun m => d ∣ m)).card : ℝ) ∧
    (((Ioc n (n + H)).filter (fun m => d ∣ m)).card : ℝ) ≤ (H : ℝ) / d + 1 := by
  rw [count_dvd_Ioc n H d hd, Nat.add_div hd]
  have hle : n / d ≤ n / d + H / d := Nat.le_add_right _ _
  have hfl : ((H / d : ℕ) : ℝ) ≤ (H : ℝ) / d := Nat.cast_div_le
  have hfl2 : (H : ℝ) / d - 1 < ((H / d : ℕ) : ℝ) := by
    have := Nat.sub_one_lt_floor ((H : ℝ) / d)
    rwa [Nat.floor_div_eq_div] at this
  split_ifs
  · rw [show n / d + H / d + 1 - n / d = H / d + 1 by omega]
    push_cast; constructor <;> linarith
  · rw [show n / d + H / d + 0 - n / d = H / d by omega]
    constructor <;> linarith

/-! ## Turán–Kubilius in a short interval -/

lemma turan_kubilius (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n H : ℕ) :
    ∑ m ∈ Ioc n (n + H), (∑ p ∈ P, (if p ∣ m then (1 : ℝ) else 0) - ∑ p ∈ P, (1 : ℝ) / p) ^ 2 ≤
      H * ∑ p ∈ P, (1 : ℝ) / p + (P.card : ℝ) ^ 2 + P.card +
        2 * (∑ p ∈ P, (1 : ℝ) / p) * P.card := by
  set L := ∑ p ∈ P, (1 : ℝ) / p with hL
  set I := Ioc n (n + H)
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).pos
  have hcount : ∀ d, 0 < d → ∑ m ∈ I, (if d ∣ m then (1 : ℝ) else 0) =
      ((I.filter (fun m => d ∣ m)).card : ℝ) := by
    intro d _; rw [Finset.sum_boole]
  -- first moment
  have hS1 : ∑ m ∈ I, ∑ p ∈ P, (if p ∣ m then (1 : ℝ) else 0) ≥ H * L - P.card := by
    rw [Finset.sum_comm]
    calc ∑ p ∈ P, ∑ m ∈ I, (if p ∣ m then (1 : ℝ) else 0) ≥ ∑ p ∈ P, ((H : ℝ) / p - 1) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [hcount p (hpos p hp)]; exact (count_dvd_bounds n H p (hpos p hp)).1
      _ = H * L - P.card := by
          rw [Finset.sum_sub_distrib, hL, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 1; refine Finset.sum_congr rfl fun p _ => by ring
  -- second moment
  have hS2 : ∑ m ∈ I, (∑ p ∈ P, (if p ∣ m then (1 : ℝ) else 0)) ^ 2 ≤
      H * L ^ 2 + H * L + (P.card : ℝ) ^ 2 + P.card := by
    have e : ∀ m, (∑ p ∈ P, (if p ∣ m then (1 : ℝ) else 0)) ^ 2 =
        ∑ p ∈ P, ∑ p' ∈ P, (if p * p' ∣ m ∧ p ≠ p' then (1 : ℝ) else 0) +
          ∑ p ∈ P, (if p ∣ m then (1 : ℝ) else 0) := by
      intro m
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.add_sum_erase P _ hp]
      have : ∑ p' ∈ P, (if p * p' ∣ m ∧ p ≠ p' then (1 : ℝ) else 0) =
          ∑ p' ∈ P.erase p, (if p ∣ m then (1 : ℝ) else 0) * (if p' ∣ m then 1 else 0) := by
        rw [← Finset.add_sum_erase P _ hp]
        simp only [ne_eq, not_true_eq_false, and_false, if_false, zero_add]
        refine Finset.sum_congr rfl fun p' hp' => ?_
        have hne : p' ≠ p := Finset.ne_of_mem_erase hp'
        have hcop : Nat.Coprime p p' :=
          (Nat.coprime_primes (hP p hp) (hP p' (Finset.mem_of_mem_erase hp'))).2 hne.symm
        by_cases h1 : p ∣ m <;> by_cases h2 : p' ∣ m
        · rw [if_pos ⟨hcop.mul_dvd_of_dvd_of_dvd h1 h2, hne.symm⟩]; simp [h1, h2]
        · rw [if_neg (fun h => h2 (dvd_trans (dvd_mul_left p' p) h.1))]; simp [h2]
        · rw [if_neg (fun h => h1 (dvd_trans (dvd_mul_right p p') h.1))]; simp [h1]
        · rw [if_neg (fun h => h1 (dvd_trans (dvd_mul_right p p') h.1))]; simp [h1]
      rw [this]
      by_cases h1 : p ∣ m <;> simp [h1, add_comm]
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    have hA : ∑ p ∈ P, ∑ m ∈ I, ∑ p' ∈ P, (if p * p' ∣ m ∧ p ≠ p' then (1 : ℝ) else 0) ≤
        H * L ^ 2 + (P.card : ℝ) ^ 2 := by
      have : ∀ p ∈ P, ∑ m ∈ I, ∑ p' ∈ P, (if p * p' ∣ m ∧ p ≠ p' then (1 : ℝ) else 0) ≤
          ∑ p' ∈ P, ((H : ℝ) / (p * p') + 1) := by
        intro p hp
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun p' hp' => ?_
        calc ∑ m ∈ I, (if p * p' ∣ m ∧ p ≠ p' then (1 : ℝ) else 0)
            ≤ ∑ m ∈ I, (if p * p' ∣ m then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun m _ => ?_
              split_ifs <;> simp_all
          _ ≤ (H : ℝ) / ((p * p' : ℕ) : ℝ) + 1 := by
              rw [hcount _ (Nat.mul_pos (hpos p hp) (hpos p' hp'))]
              exact (count_dvd_bounds n H _ (Nat.mul_pos (hpos p hp) (hpos p' hp'))).2
          _ = (H : ℝ) / (p * p') + 1 := by push_cast; ring
      refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
      rw [hL, sq, Finset.sum_mul_sum, Finset.mul_sum]
      simp_rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [sq]
      congr 1
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
        field_simp
    have hB : ∑ m ∈ I, ∑ p ∈ P, (if p ∣ m then (1 : ℝ) else 0) ≤ H * L + P.card := by
      rw [Finset.sum_comm]
      calc ∑ p ∈ P, ∑ m ∈ I, (if p ∣ m then (1 : ℝ) else 0) ≤ ∑ p ∈ P, ((H : ℝ) / p + 1) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [hcount p (hpos p hp)]; exact (count_dvd_bounds n H p (hpos p hp)).2
        _ = H * L + P.card := by
            rw [Finset.sum_add_distrib, hL, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 1; refine Finset.sum_congr rfl fun p _ => by ring
    linarith
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun p _ => by positivity
  have e2 : ∑ m ∈ I, (∑ p ∈ P, (if p ∣ m then (1 : ℝ) else 0) - L) ^ 2 =
      ∑ m ∈ I, (∑ p ∈ P, (if p ∣ m then (1 : ℝ) else 0)) ^ 2 -
        2 * L * ∑ m ∈ I, ∑ p ∈ P, (if p ∣ m then (1 : ℝ) else 0) + H * L ^ 2 := by
    simp_rw [sub_sq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ioc,
      Finset.mul_sum, Finset.mul_sum]
    simp only [nsmul_eq_mul]
    push_cast
    rw [show n + H - n = H by omega]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hL, ← Finset.mul_sum]; ring
  rw [e2]
  have h3 : 2 * L * (H * L - P.card) ≤ 2 * L * ∑ m ∈ I, ∑ p ∈ P, (if p ∣ m then (1 : ℝ) else 0) :=
    mul_le_mul_of_nonneg_left hS1 (by positivity)
  nlinarith only [h3, hS2]

/-! ## Exponential sums -/

lemma geom_block (θ : ℝ) (m₀ B : ℕ) (hr : Complex.exp (2 * Real.pi * Complex.I * θ) ≠ 1) :
    ‖∑ m ∈ Ioc m₀ (m₀ + B), Complex.exp (2 * Real.pi * Complex.I * θ * (m : ℂ))‖ ≤
      2 / ‖Complex.exp (2 * Real.pi * Complex.I * θ) - 1‖ := by
  set r := Complex.exp (2 * Real.pi * Complex.I * θ) with hrdef
  have hr1 : ‖r‖ = 1 := by
    rw [hrdef, show (2 * Real.pi * Complex.I * θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hpow : ∀ m : ℕ, Complex.exp (2 * Real.pi * Complex.I * θ * (m : ℂ)) = r ^ m := by
    intro m
    rw [show (2 * Real.pi * Complex.I * θ * (m : ℂ)) = (m : ℂ) * (2 * Real.pi * Complex.I * θ) by ring,
      Complex.exp_nat_mul]
  simp_rw [hpow]
  have hIoc : Ioc m₀ (m₀ + B) = Ico (m₀ + 1) (m₀ + B + 1) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  rw [hIoc, Finset.sum_Ico_eq_sum_range, show m₀ + B + 1 - (m₀ + 1) = B by omega]
  simp_rw [pow_add]
  rw [← Finset.mul_sum, geom_sum_eq (fun h => hr h) B]
  simp only [norm_mul, norm_pow, hr1, one_pow, one_mul]
  rw [norm_div]
  have hne : 0 < ‖r - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hr)
  gcongr
  calc ‖r ^ B - 1‖ ≤ ‖r ^ B‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hr1, one_pow, norm_one]; norm_num

lemma exp_sub_one_lower (q : ℕ) (hq : 0 < q) (y : ℝ) (h1 : 1 / (2 * q) ≤ y) (h2 : y ≤ 1 - 1 / (2 * q)) :
    2 / q ≤ ‖Complex.exp (2 * Real.pi * Complex.I * y) - 1‖ := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  rw [show (2 * Real.pi * Complex.I * y : ℂ) = Complex.I * ((2 * Real.pi * y : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * Real.pi * y / 2 = Real.pi * y by ring]
  have key : 1 / q ≤ Real.sin (Real.pi * y) := by
    rcases le_total y (1 / 2) with hy | hy
    · have hy0 : 0 ≤ y := le_trans (by positivity) h1
      have := Real.mul_le_sin (x := Real.pi * y) (mul_nonneg Real.pi_pos.le hy0)
        (by have := Real.pi_pos; nlinarith)
      have e : 2 / Real.pi * (Real.pi * y) = 2 * y := by field_simp
      rw [e] at this
      have : 1 / (q : ℝ) = 2 * (1 / (2 * q)) := by field_simp
      linarith
    · rw [show Real.pi * y = Real.pi - Real.pi * (1 - y) by ring, Real.sin_pi_sub]
      have hy0 : 0 ≤ 1 - y := by linarith [(by positivity : (0:ℝ) ≤ 1 / (2 * q))]
      have := Real.mul_le_sin (x := Real.pi * (1 - y)) (mul_nonneg Real.pi_pos.le hy0)
        (by have := Real.pi_pos; nlinarith)
      have e : 2 / Real.pi * (Real.pi * (1 - y)) = 2 * (1 - y) := by field_simp
      rw [e] at this
      have : 1 / (q : ℝ) = 2 * (1 / (2 * q)) := by field_simp
      linarith
  have hpos : 0 ≤ Real.sin (Real.pi * y) := le_trans (by positivity) key
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_nonneg hpos]
  calc 2 / (q : ℝ) = 2 * (1 / q) := by ring
    _ ≤ 2 * Real.sin (Real.pi * y) := by gcongr

lemma minor_exp (a : ℤ) (q : ℕ) (hq : 0 < q) (hcop : Int.gcd a q = 1) (α : ℝ) (h : ℤ) (h0 : h ≠ 0)
    (hh : |h| < q) (hβ : |α - a / q| * |(h : ℝ)| ≤ 1 / (2 * q)) :
    2 / q ≤ ‖Complex.exp (2 * Real.pi * Complex.I * ((α * h : ℝ) : ℂ)) - 1‖ := by
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  set r := (a * h) % (q : ℤ) with hr
  set t := (a * h) / (q : ℤ) with ht
  have hdecomp : a * h = r + q * t := by have := Int.mul_ediv_add_emod (a * h) (q : ℤ); linarith
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hqz.ne'
  have hrq : r < q := Int.emod_lt_of_pos _ hqz
  have hrne : r ≠ 0 := by
    intro hr0'
    have hdvd : (q : ℤ) ∣ a * h := Int.dvd_of_emod_eq_zero hr0'
    have : (q : ℤ) ∣ h := by
      have hc : IsCoprime (q : ℤ) a := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hcop
      exact hc.dvd_of_dvd_mul_left hdvd
    have := Int.eq_zero_of_abs_lt_dvd this hh
    exact h0 this
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show (1 : ℤ) ≤ r by omega)
  have hrq' : (r : ℝ) ≤ q - 1 := by exact_mod_cast (show r ≤ (q : ℤ) - 1 by omega)
  set y : ℝ := r / q + (α - a / q) * h with hy
  have hαh : α * h = (t : ℝ) + y := by
    have : ((a * h : ℤ) : ℝ) = r + q * t := by exact_mod_cast hdecomp
    push_cast at this
    rw [hy]; field_simp; linarith
  have hexp : Complex.exp (2 * Real.pi * Complex.I * ((α * h : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * y) := by
    rw [hαh]; push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((t : ℂ) + (y : ℂ)) = (t : ℂ) * (2 * Real.pi * Complex.I) +
        2 * Real.pi * Complex.I * y by ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  rw [hexp]
  have hb : |(α - a / q) * h| ≤ 1 / (2 * q) := by rw [abs_mul]; exact hβ
  rw [abs_le] at hb
  apply exp_sub_one_lower q hq y
  · have : 1 / (q : ℝ) ≤ r / q := by gcongr
    have e : 1 / (q : ℝ) - 1 / (2 * q) = 1 / (2 * q) := by field_simp; ring
    linarith
  · have : (r : ℝ) / q ≤ (q - 1) / q := by gcongr
    have e : ((q : ℝ) - 1) / q = 1 - 1 / q := by field_simp
    have e2 : 1 - 1 / (q : ℝ) + 1 / (2 * q) = 1 - 1 / (2 * q) := by field_simp; ring
    linarith

/-! ## The bilinear estimate -/

lemma blocks_split' (F : ℕ → ℂ) (A B K : ℕ) :
    ∑ m ∈ Ioc A (A + K * B), F m = ∑ i ∈ range K, ∑ m ∈ Ioc (A + i * B) (A + i * B + B), F m := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih, show A + (K + 1) * B = A + K * B + B by ring,
      Finset.sum_Ioc_consecutive _ (Nat.le_add_right _ _) (Nat.le_add_right _ _)]

lemma bilinear (Q : Finset ℕ) (P : ℕ) (hQ : ∀ p ∈ Q, p < 2 * P) (a b : ℕ → ℂ)
    (ha : ∀ p, ‖a p‖ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ 1) (c : ℕ → ℕ → ℂ) (hc : ∀ p m, ‖c p m‖ ≤ 1)
    (Θ : ℕ → ℂ) (Hb : ℝ) (hΘ : ∀ x, ‖Θ x‖ ≤ Hb) (hΘL : ∀ x y : ℕ, ‖Θ x - Θ y‖ ≤ 2 * |(x : ℝ) - y|)
    (A K B : ℕ) (G₀ : ℝ) (hG₀ : 0 ≤ G₀)
    (hoff : ∀ p ∈ Q, ∀ p' ∈ Q, p ≠ p' → ∀ m₀ : ℕ,
      ‖∑ m ∈ Ioc m₀ (m₀ + B), c p m * star (c p' m)‖ ≤ G₀) :
    ‖∑ p ∈ Q, ∑ m ∈ Ioc A (A + K * B), a p * b m * c p m * Θ (p * m)‖ ^ 2 ≤
      ((K * B : ℕ) : ℝ) * (K * (Q.card * Hb ^ 2 * B + (Q.card : ℝ) ^ 2 * Hb ^ 2 * G₀ +
        (Q.card : ℝ) ^ 2 * (8 * P * B ^ 2 * Hb))) := by
  have hHb : 0 ≤ Hb := le_trans (norm_nonneg _) (hΘ 0)
  set M := Ioc A (A + K * B) with hM
  set Am : ℕ → ℂ := fun m => ∑ p ∈ Q, a p * c p m * Θ (p * m) with hAm
  have hS : ∑ p ∈ Q, ∑ m ∈ M, a p * b m * c p m * Θ (p * m) = ∑ m ∈ M, b m * Am m := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hAm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hS]
  have hcard : (M.card : ℝ) = ((K * B : ℕ) : ℝ) := by
    rw [hM, Nat.card_Ioc]; congr 1; omega
  -- Cauchy–Schwarz
  have hCS : ‖∑ m ∈ M, b m * Am m‖ ^ 2 ≤ M.card * ∑ m ∈ M, ‖Am m‖ ^ 2 := by
    have h1 : ‖∑ m ∈ M, b m * Am m‖ ≤ ∑ m ∈ M, ‖Am m‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [norm_mul]
      calc ‖b m‖ * ‖Am m‖ ≤ 1 * ‖Am m‖ := by gcongr; exact hb m
        _ = ‖Am m‖ := one_mul _
    calc ‖∑ m ∈ M, b m * Am m‖ ^ 2 ≤ (∑ m ∈ M, ‖Am m‖) ^ 2 := by gcongr
      _ ≤ _ := sq_sum_le_card_mul_sum_sq
  refine hCS.trans ?_
  rw [hcard]
  gcongr
  -- expand the square
  have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = (w * star w).re := by
    intro w; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hexp : ∑ m ∈ M, ‖Am m‖ ^ 2 = (∑ p ∈ Q, ∑ p' ∈ Q, a p * star (a p') *
      ∑ m ∈ M, (c p m * star (c p' m)) * (Θ (p * m) * star (Θ (p' * m)))).re := by
    simp_rw [hsq]
    rw [← Complex.re_sum]
    congr 1
    simp_rw [hAm, star_sum, Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p' _ => ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [star_mul']
    ring
  rw [hexp]
  -- bound each pair
  have hpair : ∀ p ∈ Q, ∀ p' ∈ Q,
      ‖∑ m ∈ M, (c p m * star (c p' m)) * (Θ (p * m) * star (Θ (p' * m)))‖ ≤
        K * ((if p = p' then Hb ^ 2 * B else Hb ^ 2 * G₀) + 8 * P * B ^ 2 * Hb) := by
    intro p hp p' hp'
    rw [hM, blocks_split']
    refine (norm_sum_le _ _).trans ?_
    rw [show (K : ℝ) * ((if p = p' then Hb ^ 2 * B else Hb ^ 2 * G₀) + 8 * P * B ^ 2 * Hb) =
      ∑ i ∈ range K, ((if p = p' then Hb ^ 2 * B else Hb ^ 2 * G₀) + 8 * P * B ^ 2 * Hb) by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
    refine Finset.sum_le_sum fun i _ => ?_
    set m₀ := A + i * B
    set Z₀ := Θ (p * m₀) * star (Θ (p' * m₀))
    have e : ∑ m ∈ Ioc m₀ (m₀ + B), (c p m * star (c p' m)) * (Θ (p * m) * star (Θ (p' * m))) =
        Z₀ * ∑ m ∈ Ioc m₀ (m₀ + B), c p m * star (c p' m) +
          ∑ m ∈ Ioc m₀ (m₀ + B), (c p m * star (c p' m)) * (Θ (p * m) * star (Θ (p' * m)) - Z₀) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      have hZ : ‖Z₀‖ ≤ Hb ^ 2 := by
        rw [norm_mul, norm_star, sq]
        exact mul_le_mul (hΘ _) (hΘ _) (norm_nonneg _) hHb
      split_ifs with hpp
      · subst hpp
        have : ‖∑ m ∈ Ioc m₀ (m₀ + B), c p m * star (c p m)‖ ≤ B := by
          refine (norm_sum_le _ _).trans ?_
          calc ∑ m ∈ Ioc m₀ (m₀ + B), ‖c p m * star (c p m)‖ ≤ ∑ m ∈ Ioc m₀ (m₀ + B), (1 : ℝ) := by
                refine Finset.sum_le_sum fun m _ => ?_
                rw [norm_mul, norm_star]
                calc ‖c p m‖ * ‖c p m‖ ≤ 1 * 1 := mul_le_mul (hc p m) (hc p m) (norm_nonneg _) zero_le_one
                  _ = 1 := one_mul _
            _ = B := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]; congr 1; omega
        exact mul_le_mul hZ this (norm_nonneg _) (by positivity)
      · exact mul_le_mul hZ (hoff p hp p' hp' hpp m₀) (norm_nonneg _) (by positivity)
    · refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ m ∈ Ioc m₀ (m₀ + B),
          ‖(c p m * star (c p' m)) * (Θ (p * m) * star (Θ (p' * m)) - Z₀)‖ ≤ 8 * P * B * Hb := by
        intro m hm
        rw [Finset.mem_Ioc] at hm
        have hcc : ‖c p m * star (c p' m)‖ ≤ 1 := by
          rw [norm_mul, norm_star]
          calc ‖c p m‖ * ‖c p' m‖ ≤ 1 * 1 := mul_le_mul (hc p m) (hc p' m) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul _
        have hd1 : ‖Θ (p * m) - Θ (p * m₀)‖ ≤ 4 * P * B := by
          refine (hΘL _ _).trans ?_
          have h1 : ((p * m : ℕ) : ℝ) - ((p * m₀ : ℕ) : ℝ) = p * ((m : ℝ) - m₀) := by push_cast; ring
          rw [h1, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have h2 : |(m : ℝ) - m₀| ≤ B := by
            rw [abs_le]; constructor
            · have : (m₀ : ℝ) < m := by exact_mod_cast hm.1
              linarith [(Nat.cast_nonneg B : (0:ℝ) ≤ B)]
            · have : (m : ℝ) ≤ m₀ + B := by exact_mod_cast hm.2
              linarith
          have h3 : (p : ℝ) ≤ 2 * P := by exact_mod_cast (hQ p hp).le
          calc 2 * ((p : ℝ) * |(m : ℝ) - m₀|) ≤ 2 * ((2 * P) * B) := by gcongr
            _ = 4 * P * B := by ring
        have hd2 : ‖Θ (p' * m) - Θ (p' * m₀)‖ ≤ 4 * P * B := by
          refine (hΘL _ _).trans ?_
          have h1 : ((p' * m : ℕ) : ℝ) - ((p' * m₀ : ℕ) : ℝ) = p' * ((m : ℝ) - m₀) := by push_cast; ring
          rw [h1, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have h2 : |(m : ℝ) - m₀| ≤ B := by
            rw [abs_le]; constructor
            · have : (m₀ : ℝ) < m := by exact_mod_cast hm.1
              linarith [(Nat.cast_nonneg B : (0:ℝ) ≤ B)]
            · have : (m : ℝ) ≤ m₀ + B := by exact_mod_cast hm.2
              linarith
          have h3 : (p' : ℝ) ≤ 2 * P := by exact_mod_cast (hQ p' hp').le
          calc 2 * ((p' : ℝ) * |(m : ℝ) - m₀|) ≤ 2 * ((2 * P) * B) := by gcongr
            _ = 4 * P * B := by ring
        have e2 : Θ (p * m) * star (Θ (p' * m)) - Z₀ =
            (Θ (p * m) - Θ (p * m₀)) * star (Θ (p' * m)) +
              Θ (p * m₀) * star (Θ (p' * m) - Θ (p' * m₀)) := by
          simp only [Z₀, star_sub]; ring
        rw [norm_mul, e2]
        have h4 : ‖(Θ (p * m) - Θ (p * m₀)) * star (Θ (p' * m)) +
            Θ (p * m₀) * star (Θ (p' * m) - Θ (p' * m₀))‖ ≤ 8 * P * B * Hb := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_star, norm_star]
          have := mul_le_mul hd1 (hΘ (p' * m)) (norm_nonneg _) (by positivity)
          have := mul_le_mul (hΘ (p * m₀)) hd2 (norm_nonneg _) hHb
          linarith
        calc ‖c p m * star (c p' m)‖ * _ ≤ 1 * (8 * P * B * Hb) :=
              mul_le_mul hcc h4 (norm_nonneg _) zero_le_one
          _ = 8 * P * B * Hb := one_mul _
      calc _ ≤ ∑ m ∈ Ioc m₀ (m₀ + B), (8 * P * B * Hb : ℝ) := Finset.sum_le_sum hterm
        _ = 8 * P * B ^ 2 * Hb := by
            rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, show m₀ + B - m₀ = B by omega]; ring
  -- sum over pairs
  calc (∑ p ∈ Q, ∑ p' ∈ Q, a p * star (a p') *
        ∑ m ∈ M, (c p m * star (c p' m)) * (Θ (p * m) * star (Θ (p' * m)))).re
      ≤ ‖∑ p ∈ Q, ∑ p' ∈ Q, a p * star (a p') *
        ∑ m ∈ M, (c p m * star (c p' m)) * (Θ (p * m) * star (Θ (p' * m)))‖ := Complex.re_le_norm _
    _ ≤ ∑ p ∈ Q, ∑ p' ∈ Q, K * ((if p = p' then Hb ^ 2 * B else Hb ^ 2 * G₀) + 8 * P * B ^ 2 * Hb) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p' hp' => ?_)
        rw [norm_mul, norm_mul, norm_star]
        have hap : ‖a p‖ * ‖a p'‖ ≤ 1 := by
          calc ‖a p‖ * ‖a p'‖ ≤ 1 * 1 := mul_le_mul (ha p) (ha p') (norm_nonneg _) zero_le_one
            _ = 1 := one_mul _
        calc ‖a p‖ * ‖a p'‖ * _ ≤ 1 * _ := mul_le_mul hap (hpair p hp p' hp') (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
    _ ≤ K * (Q.card * Hb ^ 2 * B + (Q.card : ℝ) ^ 2 * Hb ^ 2 * G₀ +
        (Q.card : ℝ) ^ 2 * (8 * P * B ^ 2 * Hb)) := by
        have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        have hinner : ∀ p ∈ Q, ∑ p' ∈ Q, (K : ℝ) * ((if p = p' then Hb ^ 2 * B else Hb ^ 2 * G₀) +
            8 * P * B ^ 2 * Hb) ≤ K * (Hb ^ 2 * B + Q.card * (Hb ^ 2 * G₀) + Q.card * (8 * P * B ^ 2 * Hb)) := by
          intro p hp
          rw [← Finset.mul_sum]
          gcongr
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.add_sum_erase Q _ hp]
          simp only [if_true]
          have : ∑ p' ∈ Q.erase p, (if p = p' then Hb ^ 2 * B else Hb ^ 2 * G₀) ≤ Q.card * (Hb ^ 2 * G₀) := by
            calc ∑ p' ∈ Q.erase p, (if p = p' then Hb ^ 2 * B else Hb ^ 2 * G₀)
                = ∑ p' ∈ Q.erase p, Hb ^ 2 * G₀ := by
                  refine Finset.sum_congr rfl fun p' hp' => ?_
                  rw [if_neg (Finset.ne_of_mem_erase hp').symm]
              _ ≤ Q.card * (Hb ^ 2 * G₀) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
                  gcongr
                  exact Finset.erase_subset p Q
          linarith
        refine (Finset.sum_le_sum hinner).trans (le_of_eq ?_)
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-! ## The dual weight `Θ` -/

lemma theta_bound (θ : ℕ → ℂ) (hθ : ∀ n, ‖θ n‖ ≤ 1) (Y H x : ℕ) :
    ‖∑ n ∈ Ico Y (2 * Y), (if n < x ∧ x ≤ n + H then θ n else 0)‖ ≤ H := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Ico Y (2 * Y), ‖(if n < x ∧ x ≤ n + H then θ n else 0)‖
      ≤ ∑ n ∈ Ico Y (2 * Y), (if n < x ∧ x ≤ n + H then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun n _ => ?_
        split_ifs
        · exact hθ n
        · simp
    _ = (((Ico Y (2 * Y)).filter (fun n => n < x ∧ x ≤ n + H)).card : ℝ) := by rw [Finset.sum_boole]
    _ ≤ ((Ico (x - H) x).card : ℝ) := by
        gcongr
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
        omega
    _ ≤ H := by rw [Nat.card_Ico]; exact_mod_cast (by omega : x - (x - H) ≤ H)

lemma theta_lip_le (θ : ℕ → ℂ) (hθ : ∀ n, ‖θ n‖ ≤ 1) (Y H x y : ℕ) (hxy : x ≤ y) :
    ‖∑ n ∈ Ico Y (2 * Y), (if n < x ∧ x ≤ n + H then θ n else 0) -
      ∑ n ∈ Ico Y (2 * Y), (if n < y ∧ y ≤ n + H then θ n else 0)‖ ≤ 2 * ((y : ℝ) - x) := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  set D := (Ico Y (2 * Y)).filter (fun n => ¬((n < x ∧ x ≤ n + H) ↔ (n < y ∧ y ≤ n + H)))
  calc ∑ n ∈ Ico Y (2 * Y), ‖(if n < x ∧ x ≤ n + H then θ n else 0) -
        (if n < y ∧ y ≤ n + H then θ n else 0)‖
      ≤ ∑ n ∈ Ico Y (2 * Y), (if ¬((n < x ∧ x ≤ n + H) ↔ (n < y ∧ y ≤ n + H)) then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun n _ => ?_
        by_cases h1 : n < x ∧ x ≤ n + H <;> by_cases h2 : n < y ∧ y ≤ n + H <;> simp [h1, h2, hθ n]
    _ = (D.card : ℝ) := by rw [Finset.sum_boole]
    _ ≤ ((Ico (x - H) (y - H) ∪ Ico x y).card : ℝ) := by
        gcongr
        intro n hn
        simp only [D, Finset.mem_filter, Finset.mem_Ico, Finset.mem_union] at hn ⊢
        omega
    _ ≤ ((Ico (x - H) (y - H)).card + (Ico x y).card : ℕ) := by exact_mod_cast Finset.card_union_le _ _
    _ ≤ 2 * ((y : ℝ) - x) := by
        rw [Nat.card_Ico, Nat.card_Ico]
        have : y - H - (x - H) + (y - x) ≤ 2 * (y - x) := by omega
        have h2 : ((y - H - (x - H) + (y - x) : ℕ) : ℝ) ≤ ((2 * (y - x) : ℕ) : ℝ) := by exact_mod_cast this
        rw [Nat.cast_mul, Nat.cast_sub hxy] at h2
        push_cast at h2 ⊢
        linarith

lemma theta_lip (θ : ℕ → ℂ) (hθ : ∀ n, ‖θ n‖ ≤ 1) (Y H x y : ℕ) :
    ‖∑ n ∈ Ico Y (2 * Y), (if n < x ∧ x ≤ n + H then θ n else 0) -
      ∑ n ∈ Ico Y (2 * Y), (if n < y ∧ y ≤ n + H then θ n else 0)‖ ≤ 2 * |(x : ℝ) - y| := by
  rcases le_total x y with h | h
  · refine (theta_lip_le θ hθ Y H x y h).trans (le_of_eq ?_)
    rw [abs_of_nonpos (by exact_mod_cast (show (x : ℝ) - y ≤ 0 by
      have : (x : ℝ) ≤ y := by exact_mod_cast h
      linarith))]
    ring
  · rw [norm_sub_rev]
    refine (theta_lip_le θ hθ Y H y x h).trans (le_of_eq ?_)
    have : (y : ℝ) ≤ x := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]

/-! ## Off-diagonal exponential sums on minor arcs -/

lemma off_bound (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q) (hcop : Int.gcd a q = 1) (p p' : ℕ) (hne : p ≠ p')
    (hlt : |(p : ℤ) - p'| < q) (hβ : |α - a / q| * |(p : ℝ) - p'| ≤ 1 / (2 * q)) (m₀ B : ℕ) :
    ‖∑ m ∈ Ioc m₀ (m₀ + B), Complex.exp (2 * Real.pi * Complex.I * α * ((p * m : ℕ) : ℂ)) *
      star (Complex.exp (2 * Real.pi * Complex.I * α * ((p' * m : ℕ) : ℂ)))‖ ≤ q := by
  set θ : ℝ := α * ((p : ℝ) - p') with hθ
  have he : ∀ m : ℕ, Complex.exp (2 * Real.pi * Complex.I * α * ((p * m : ℕ) : ℂ)) *
      star (Complex.exp (2 * Real.pi * Complex.I * α * ((p' * m : ℕ) : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * θ * (m : ℂ)) := by
    intro m
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast, hθ]
    push_cast
    ring
  simp_rw [he]
  have hh0 : ((p : ℤ) - p') ≠ 0 := by intro h; apply hne; omega
  have hlow := minor_exp a q hq hcop α ((p : ℤ) - p') hh0 hlt (by push_cast; exact hβ)
  have hθ' : ((α * (((p : ℤ) - p' : ℤ) : ℝ) : ℝ) : ℂ) = (θ : ℂ) := by rw [hθ]; push_cast; ring
  rw [hθ'] at hlow
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hpos : 0 < ‖Complex.exp (2 * Real.pi * Complex.I * θ) - 1‖ := lt_of_lt_of_le (by positivity) hlow
  have hne1 : Complex.exp (2 * Real.pi * Complex.I * θ) ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hpos; exact lt_irrefl 0 hpos
  refine (geom_block θ m₀ B hne1).trans ?_
  rw [div_le_iff₀ hpos]
  calc (2 : ℝ) = q * (2 / q) := by field_simp
    _ ≤ q * ‖Complex.exp (2 * Real.pi * Complex.I * θ) - 1‖ := by gcongr

/-! ## One dyadic scale -/

lemma scale_bound (g : ℕ → ℂ) (hb : ∀ n, ‖g n‖ ≤ 1) (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : Int.gcd a q = 1) (Q : Finset ℕ) (P : ℕ) (hQ : ∀ p ∈ Q, P ≤ p ∧ p < 2 * P)
    (hPq : P ≤ q) (hβ : |α - a / q| * P ≤ 1 / (2 * q))
    (Θ : ℕ → ℂ) (Hb : ℝ) (hΘ : ∀ x, ‖Θ x‖ ≤ Hb) (hΘL : ∀ x y : ℕ, ‖Θ x - Θ y‖ ≤ 2 * |(x : ℝ) - y|)
    (A K B : ℕ) (hB : 0 < B) (δ : ℝ) (hδ : 0 ≤ δ) (hPB : (P : ℝ) * B ≤ δ * Hb) :
    ‖∑ p ∈ Q, ∑ m ∈ Ioc A (A + K * B),
        g p * g m * Complex.exp (2 * Real.pi * Complex.I * α * ((p * m : ℕ) : ℂ)) * Θ (p * m)‖ ≤
      ((K * B : ℕ) : ℝ) * Hb * (Real.sqrt Q.card + Q.card * Real.sqrt (q / B) +
        Real.sqrt (8 * δ) * Q.card) := by
  have hHb : 0 ≤ Hb := le_trans (norm_nonneg _) (hΘ 0)
  have hc : ∀ p m : ℕ, ‖Complex.exp (2 * Real.pi * Complex.I * α * ((p * m : ℕ) : ℂ))‖ ≤ 1 := by
    intro p m
    rw [show (2 * Real.pi * Complex.I * α * ((p * m : ℕ) : ℂ)) =
      ((2 * Real.pi * α * ((p * m : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hoff : ∀ p ∈ Q, ∀ p' ∈ Q, p ≠ p' → ∀ m₀ : ℕ,
      ‖∑ m ∈ Ioc m₀ (m₀ + B), (fun p m => Complex.exp (2 * Real.pi * Complex.I * α * ((p * m : ℕ) : ℂ))) p m *
        star ((fun p m => Complex.exp (2 * Real.pi * Complex.I * α * ((p * m : ℕ) : ℂ))) p' m)‖ ≤ q := by
    intro p hp p' hp' hne m₀
    have h1 := hQ p hp
    have h2 := hQ p' hp'
    refine off_bound α a q hq hcop p p' hne ?_ ?_ m₀ B
    · rw [abs_lt]; constructor <;> omega
    · have hd : |(p : ℝ) - p'| ≤ P := by
        rw [abs_le]
        have a1 : (P : ℝ) ≤ p := by exact_mod_cast h1.1
        have a2 : (p : ℝ) < 2 * P := by exact_mod_cast h1.2
        have a3 : (P : ℝ) ≤ p' := by exact_mod_cast h2.1
        have a4 : (p' : ℝ) < 2 * P := by exact_mod_cast h2.2
        constructor <;> linarith
      calc |α - a / q| * |(p : ℝ) - p'| ≤ |α - a / q| * P := by gcongr
        _ ≤ 1 / (2 * q) := hβ
  have hbil := bilinear Q P (fun p hp => (hQ p hp).2) g g hb hb
    (fun p m => Complex.exp (2 * Real.pi * Complex.I * α * ((p * m : ℕ) : ℂ))) hc Θ Hb hΘ hΘL A K B q
    (Nat.cast_nonneg q) hoff
  set N : ℝ := (Q.card : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  set KB : ℝ := ((K * B : ℕ) : ℝ) with hKB
  have hKBe : KB = (K : ℝ) * B := by rw [hKB]; push_cast; ring
  have hKB0 : 0 ≤ KB := Nat.cast_nonneg _
  set X := N + N ^ 2 * (q / B) + 8 * δ * N ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  have hbound : KB * (K * (N * Hb ^ 2 * B + N ^ 2 * Hb ^ 2 * q + N ^ 2 * (8 * P * B ^ 2 * Hb))) ≤
      (KB * Hb) ^ 2 * X := by
    have e1 : (K : ℝ) * (N * Hb ^ 2 * B + N ^ 2 * Hb ^ 2 * q + N ^ 2 * (8 * P * B ^ 2 * Hb)) =
        KB * (Hb ^ 2 * (N + N ^ 2 * (q / B))) + KB * (N ^ 2 * 8 * Hb * (P * B)) := by
      rw [hKBe]; field_simp
    rw [e1]
    have h2 : KB * (N ^ 2 * 8 * Hb * (P * B)) ≤ KB * (N ^ 2 * 8 * Hb * (δ * Hb)) := by gcongr
    have : KB * (KB * (Hb ^ 2 * (N + N ^ 2 * (q / B))) + KB * (N ^ 2 * 8 * Hb * (P * B))) ≤
        KB * (KB * (Hb ^ 2 * (N + N ^ 2 * (q / B))) + KB * (N ^ 2 * 8 * Hb * (δ * Hb))) := by gcongr
    refine this.trans (le_of_eq ?_)
    rw [hX]; ring
  have hsq : ‖∑ p ∈ Q, ∑ m ∈ Ioc A (A + K * B),
      g p * g m * Complex.exp (2 * Real.pi * Complex.I * α * ((p * m : ℕ) : ℂ)) * Θ (p * m)‖ ≤
      KB * Hb * Real.sqrt X := by
    rw [← Real.sqrt_sq (norm_nonneg _), show KB * Hb * Real.sqrt X = Real.sqrt ((KB * Hb) ^ 2 * X) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (hbil.trans hbound)
  refine hsq.trans ?_
  gcongr
  rw [hX]
  calc Real.sqrt (N + N ^ 2 * (q / B) + 8 * δ * N ^ 2)
      ≤ Real.sqrt (N + N ^ 2 * (q / B)) + Real.sqrt (8 * δ * N ^ 2) :=
        Real.sqrt_le_sqrt (le_refl _) |>.trans (by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (N + N ^ 2 * (q / B)) + Real.sqrt (8 * δ * N ^ 2))]
          apply Real.sqrt_le_sqrt
          nlinarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ N + N ^ 2 * (q / B)),
            Real.sq_sqrt (by positivity : (0:ℝ) ≤ 8 * δ * N ^ 2),
            Real.sqrt_nonneg (N + N ^ 2 * (q / B)), Real.sqrt_nonneg (8 * δ * N ^ 2)])
    _ ≤ (Real.sqrt N + Real.sqrt (N ^ 2 * (q / B))) + Real.sqrt (8 * δ * N ^ 2) := by
        gcongr
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt N + Real.sqrt (N ^ 2 * (q / B)))]
        apply Real.sqrt_le_sqrt
        nlinarith [Real.sq_sqrt hN0, Real.sq_sqrt (by positivity : (0:ℝ) ≤ N ^ 2 * (q / B)),
          Real.sqrt_nonneg N, Real.sqrt_nonneg (N ^ 2 * (q / B))]
    _ = Real.sqrt N + N * Real.sqrt (q / B) + Real.sqrt (8 * δ) * N := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hN0, Real.sqrt_mul (by positivity),
          Real.sqrt_sq hN0]

/-! ## The prime-weighted sum as a bilinear form -/

lemma omega_identity (g : ℕ → ℂ) (hmul : ∀ m n, g (m * n) = g m * g n) (Pset : Finset ℕ)
    (hP : ∀ p ∈ Pset, 0 < p) (n H : ℕ) (α : ℝ) (R : ℕ → Finset ℕ)
    (hR : ∀ p ∈ Pset, ∀ m, n < p * m → p * m ≤ n + H → m ∈ R p) :
    ∑ j ∈ Icc 1 H, (∑ p ∈ Pset, (if p ∣ n + j then (1 : ℂ) else 0)) * g (n + j) *
        Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ)) =
      Complex.exp (-(2 * Real.pi * Complex.I * α * (n : ℂ))) *
        ∑ p ∈ Pset, ∑ m ∈ R p, (if n < p * m ∧ p * m ≤ n + H then
          g p * g m * Complex.exp (2 * Real.pi * Complex.I * α * ((p * m : ℕ) : ℂ)) else 0) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 := hP p hp
  rw [Finset.mul_sum]
  simp_rw [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_nbij' (fun j : ℕ => (n + j) / p) (fun m : ℕ => p * m - n)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    simp only [Finset.mem_filter]
    obtain ⟨⟨h1, h2⟩, h3⟩ := hj
    have e : p * ((n + j) / p) = n + j := Nat.mul_div_cancel' h3
    refine ⟨hR p hp _ (by omega) (by omega), by omega, by omega⟩
  · intro m hm
    simp only [Finset.mem_filter] at hm
    simp only [Finset.mem_filter, Finset.mem_Icc]
    obtain ⟨_, h1, h2⟩ := hm
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [show n + (p * m - n) = p * m by omega]
    exact dvd_mul_right p m
  · intro j hj
    simp only [Finset.mem_filter] at hj
    have e : p * ((n + j) / p) = n + j := Nat.mul_div_cancel' hj.2
    omega
  · intro m hm
    simp only [Finset.mem_filter] at hm
    rw [show n + (p * m - n) = p * m by omega, Nat.mul_div_cancel_left m hp0]
  · intro j hj
    simp only [Finset.mem_filter] at hj
    have e : p * ((n + j) / p) = n + j := Nat.mul_div_cancel' hj.2
    rw [← hmul, e]
    have hx : Complex.exp (2 * Real.pi * Complex.I * α * ((n + j : ℕ) : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * α * (n : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hx]; ring

lemma sum_abs_le_sqrt (s : Finset ℕ) (x : ℕ → ℝ) :
    ∑ n ∈ s, |x n| ≤ Real.sqrt (s.card * ∑ n ∈ s, x n ^ 2) := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := s) (f := fun n => |x n|)
  simp only [sq_abs] at h1
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun n _ => abs_nonneg (x n))]
  exact Real.sqrt_le_sqrt h1

lemma tk_pointwise (g : ℕ → ℂ) (hb : ∀ n, ‖g n‖ ≤ 1) (Pset : Finset ℕ) (hP : ∀ p ∈ Pset, p.Prime)
    (hL : 0 < ∑ p ∈ Pset, (1 : ℝ) / p) (n H : ℕ) (α : ℝ) :
    ‖∑ j ∈ Icc 1 H, g (n + j) * Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ)) -
      (1 / ((∑ p ∈ Pset, (1 : ℝ) / p : ℝ) : ℂ)) *
        ∑ j ∈ Icc 1 H, (∑ p ∈ Pset, (if p ∣ n + j then (1 : ℂ) else 0)) * g (n + j) *
          Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖ ≤
      (1 / ∑ p ∈ Pset, (1 : ℝ) / p) * Real.sqrt (H * (H * ∑ p ∈ Pset, (1 : ℝ) / p +
        (Pset.card : ℝ) ^ 2 + Pset.card + 2 * (∑ p ∈ Pset, (1 : ℝ) / p) * Pset.card)) := by
  set L := ∑ p ∈ Pset, (1 : ℝ) / p with hLdef
  set ω : ℕ → ℝ := fun m => ∑ p ∈ Pset, (if p ∣ m then (1 : ℝ) else 0) with hω
  have hωc : ∀ m, (∑ p ∈ Pset, (if p ∣ m then (1 : ℂ) else 0)) = ((ω m : ℝ) : ℂ) := by
    intro m; rw [hω]; simp only [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  simp_rw [hωc]
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have e : ∑ j ∈ Icc 1 H, g (n + j) * Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ)) -
      (1 / (L : ℂ)) * ∑ j ∈ Icc 1 H, ((ω (n + j) : ℝ) : ℂ) * g (n + j) *
        Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ)) =
      (1 / (L : ℂ)) * ∑ j ∈ Icc 1 H, (((L - ω (n + j) : ℝ)) : ℂ) * (g (n + j) *
        Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  rw [e, norm_mul]
  have hn1 : ‖(1 / (L : ℂ))‖ = 1 / L := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
  rw [hn1]
  gcongr
  have hexp1 : ∀ j : ℕ, ‖Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖ = 1 := by
    intro j
    rw [show (2 * Real.pi * Complex.I * α * (j : ℂ)) = ((2 * Real.pi * α * j : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  calc ‖∑ j ∈ Icc 1 H, (((L - ω (n + j) : ℝ)) : ℂ) * (g (n + j) *
        Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ)))‖
      ≤ ∑ j ∈ Icc 1 H, |L - ω (n + j)| := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, norm_mul, hexp1, mul_one, Complex.norm_real, Real.norm_eq_abs]
        calc |L - ω (n + j)| * ‖g (n + j)‖ ≤ |L - ω (n + j)| * 1 := by gcongr; exact hb _
          _ = _ := mul_one _
    _ ≤ Real.sqrt ((Icc 1 H).card * ∑ j ∈ Icc 1 H, (L - ω (n + j)) ^ 2) := sum_abs_le_sqrt _ _
    _ ≤ _ := by
        apply Real.sqrt_le_sqrt
        rw [Nat.card_Icc, show H + 1 - 1 = H by omega]
        gcongr
        have hshift : ∑ j ∈ Icc 1 H, (L - ω (n + j)) ^ 2 = ∑ m ∈ Ioc n (n + H), (ω m - L) ^ 2 := by
          apply Finset.sum_nbij' (fun j : ℕ => n + j) (fun m : ℕ => m - n)
          · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_Ioc]; omega
          · intro m hm; simp only [Finset.mem_Ioc] at hm; simp only [Finset.mem_Icc]; omega
          · intro j _; simp
          · intro m hm; simp only [Finset.mem_Ioc] at hm; omega
          · intro j _; ring
        rw [hshift]
        exact turan_kubilius Pset hP n H

/-! ## Parameter lemmas -/

lemma recip_large (k : ℕ) (T : ℝ) : ∃ K : ℕ, T ≤ ∑ p ∈ (Ico k K).filter Nat.Prime, (1 : ℝ) / p := by
  by_contra hcon
  push_neg at hcon
  apply not_summable_one_div_on_primes
  apply summable_of_sum_range_le (c := ∑ p ∈ (range k).filter Nat.Prime, (1 : ℝ) / p + T)
  · intro n
    simp only [Set.indicator]
    split_ifs <;> positivity
  · intro n
    have e : ∀ s : Finset ℕ, ∑ i ∈ s, Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i =
        ∑ p ∈ s.filter Nat.Prime, (1 : ℝ) / p := by
      intro s
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Set.indicator, Set.mem_setOf_eq]
    rw [e]
    calc ∑ p ∈ (range n).filter Nat.Prime, (1 : ℝ) / p
        ≤ ∑ p ∈ (range (max n k)).filter Nat.Prime, (1 : ℝ) / p := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
            exact ⟨lt_of_lt_of_le hx.1 (le_max_left _ _), hx.2⟩
          · intro _ _ _; positivity
      _ = ∑ p ∈ (range k).filter Nat.Prime, (1 : ℝ) / p +
            ∑ p ∈ (Ico k (max n k)).filter Nat.Prime, (1 : ℝ) / p := by
          rw [← Finset.sum_union]
          · congr 1
            ext x
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
            constructor
            · rintro ⟨h1, h2⟩
              by_cases hx : x < k
              · exact Or.inl ⟨hx, h2⟩
              · exact Or.inr ⟨⟨by omega, h1⟩, h2⟩
            · rintro (⟨h1, h2⟩ | ⟨⟨h1, h3⟩, h2⟩)
              · exact ⟨lt_of_lt_of_le h1 (le_max_right _ _), h2⟩
              · exact ⟨h3, h2⟩
          · rw [Finset.disjoint_left]
            intro x h1 h2
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at h1 h2
            omega
      _ ≤ _ := by linarith [(hcon (max n k)).le]

lemma geom_scales (k₁ k₂ : ℕ) :
    ∑ k ∈ Ico k₁ k₂, (1 / Real.sqrt 2) ^ k ≤ 4 * (1 / Real.sqrt 2) ^ k₁ := by
  set r := 1 / Real.sqrt 2 with hr
  have hs2 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; exact hs2
  have hr34 : r ≤ 3 / 4 := by
    rw [hr, div_le_iff₀ (by linarith)]
    have : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
      rw [show (4 / 3 : ℝ) = Real.sqrt ((4 / 3) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  rcases le_or_gt k₂ k₁ with h | h
  · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]; positivity
  rw [Finset.sum_Ico_eq_sum_range]
  simp_rw [pow_add]
  rw [← Finset.mul_sum, mul_comm]
  gcongr
  rw [geom_sum_eq hr1.ne]
  have : 0 < 1 - r := by linarith
  rw [div_le_iff_of_neg (by linarith)]
  have hpow : 0 ≤ r ^ (k₂ - k₁) := pow_nonneg hr0 _
  nlinarith

lemma rpow_three_halves (x : ℝ) (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rcases hx.eq_or_lt with h | h
  · subst h; simp only [zero_mul]; exact Real.zero_rpow (by norm_num)
  · rw [Real.rpow_add h, Real.rpow_one]

lemma eventually_log_pow_le_sqrt (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ k ≤ δ * Real.sqrt x := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound hδ
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), Real.rpow_natCast] at hx
  rw [Real.sqrt_eq_rpow]
  exact hx

lemma eventually_W (C₀ C₁ : ℝ) : ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
    C₀ ≤ Real.log H ^ (3 / 2 : ℝ) ∧ Real.log H ^ (3 / 2 : ℝ) ≤ Real.sqrt H ∧ C₁ ≤ Real.sqrt H ∧
    1 ≤ Real.log H ^ (3 / 2 : ℝ) := by
  have h1 : ∀ᶠ H : ℝ in Filter.atTop, max 1 C₀ ≤ Real.log H :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop _)
  have h2 := eventually_log_pow_le_sqrt 2 1 one_pos
  have h3 : ∀ᶠ H : ℝ in Filter.atTop, C₁ ≤ Real.sqrt H := by
    filter_upwards [Filter.eventually_ge_atTop (C₁ ^ 2)] with H hH
    calc C₁ ≤ |C₁| := le_abs_self _
      _ = Real.sqrt (C₁ ^ 2) := (Real.sqrt_sq_eq_abs C₁).symm
      _ ≤ Real.sqrt H := Real.sqrt_le_sqrt hH
  obtain ⟨H₀, hH₀⟩ := Filter.eventually_atTop.1
    (tendsto_natCast_atTop_atTop.eventually (h1.and (h2.and h3)))
  refine ⟨H₀, fun H hH => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hH₀ H hH
  have hx1 : 1 ≤ Real.log H := le_trans (le_max_left _ _) a1
  have hx0 : 0 ≤ Real.log H := by linarith
  rw [rpow_three_halves _ hx0]
  have hs1 : 1 ≤ Real.sqrt (Real.log H) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hx1
  have hsx : Real.sqrt (Real.log H) ≤ Real.log H := by
    calc Real.sqrt (Real.log H) = Real.sqrt (Real.log H) * 1 := (mul_one _).symm
      _ ≤ Real.sqrt (Real.log H) * Real.sqrt (Real.log H) := by gcongr
      _ = Real.log H := Real.mul_self_sqrt hx0
  refine ⟨?_, ?_, a3, ?_⟩
  · calc C₀ ≤ Real.log H := le_trans (le_max_right _ _) a1
      _ = Real.log H * 1 := (mul_one _).symm
      _ ≤ Real.log H * Real.sqrt (Real.log H) := by gcongr
  · calc Real.log H * Real.sqrt (Real.log H) ≤ Real.log H * Real.log H := by gcongr
      _ = Real.log H ^ 2 := by ring
      _ ≤ 1 * Real.sqrt H := a2
      _ = Real.sqrt H := one_mul _
  · exact one_le_mul_of_one_le_of_one_le hx1 hs1

lemma scale_arith (Y H P : ℕ) (hP : 0 < P) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hY : H ≤ Y)
    (hB : 2 * (P : ℝ) ≤ δ * H) :
    0 < ⌊δ * H / P⌋₊ ∧ (P : ℝ) * ⌊δ * H / P⌋₊ ≤ δ * H ∧ δ * H / (2 * P) ≤ ⌊δ * H / P⌋₊ ∧
    (((((2 * Y + H) / P) / ⌊δ * H / P⌋₊ + 1) * ⌊δ * H / P⌋₊ : ℕ) : ℝ) ≤ 4 * Y / P ∧
    (∀ p : ℕ, P ≤ p → p < 2 * P → ∀ n ∈ Ico Y (2 * Y), ∀ m, n < p * m → p * m ≤ n + H →
      m ∈ Ioc (Y / (2 * P)) (Y / (2 * P) + (((2 * Y + H) / P) / ⌊δ * H / P⌋₊ + 1) * ⌊δ * H / P⌋₊)) := by
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  set x : ℝ := δ * H / P with hx
  have hx2 : 2 ≤ x := by rw [hx, le_div_iff₀ hPr]; linarith
  set B := ⌊x⌋₊ with hBdef
  have hBle : (B : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hBgt : x - 1 < B := Nat.sub_one_lt_floor x
  have hB0 : 0 < B := by
    have : (0 : ℝ) < B := by linarith
    exact_mod_cast this
  refine ⟨hB0, ?_, ?_, ?_, ?_⟩
  · calc (P : ℝ) * B ≤ P * x := by gcongr
      _ = δ * H := by rw [hx]; field_simp
  · have : δ * H / (2 * P) = x / 2 := by rw [hx]; field_simp
    rw [this]; linarith
  · set X := (2 * Y + H) / P with hX
    have h1 : (X / B + 1) * B ≤ X + B := by
      have := Nat.div_mul_le_self X B
      nlinarith
    have h2 : (X : ℝ) ≤ (2 * Y + H : ℕ) / P := Nat.cast_div_le
    have h3 : ((X / B + 1) * B : ℕ) ≤ (X : ℝ) + B := by exact_mod_cast h1
    have hYr : (H : ℝ) ≤ Y := by exact_mod_cast hY
    have h4 : (B : ℝ) ≤ H / P := by
      calc (B : ℝ) ≤ x := hBle
        _ = δ * H / P := hx
        _ ≤ 1 * H / P := by gcongr
        _ = H / P := by ring
    calc (((X / B + 1) * B : ℕ) : ℝ) ≤ X + B := h3
      _ ≤ (2 * Y + H : ℕ) / P + H / P := by gcongr
      _ = (2 * Y + 2 * H) / P := by push_cast; ring
      _ ≤ 4 * Y / P := by gcongr; linarith
  · intro p hp1 hp2 n hn m hm1 hm2
    rw [Finset.mem_Ico] at hn
    rw [Finset.mem_Ioc]
    constructor
    · rw [Nat.div_lt_iff_lt_mul (by omega)]
      have : p * m < 2 * P * m := Nat.mul_lt_mul_of_pos_right hp2 (by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at hm1
        · exact h)
      nlinarith
    · have hm : m ≤ (2 * Y + H) / P := by
        rw [Nat.le_div_iff_mul_le hP]
        have : P * m ≤ p * m := Nat.mul_le_mul_right m hp1
        nlinarith
      have := Nat.lt_div_mul_add (a := (2 * Y + H) / P) hB0
      calc m ≤ (2 * Y + H) / P := hm
        _ ≤ (2 * Y + H) / P / B * B + B := this.le
        _ = ((2 * Y + H) / P / B + 1) * B := by ring
        _ ≤ _ := Nat.le_add_left _ _

lemma tk_numeric (ε H L N sH : ℝ) (hε : 0 < ε) (hL1 : 1 ≤ L) (hL80 : 80 / ε ^ 2 ≤ L)
    (hN0 : 0 ≤ N) (hNs : N ≤ sH) (hsH1 : 1 ≤ sH) (hsH2 : sH * sH = H) :
    (1 / L) * Real.sqrt (H * (H * L + N ^ 2 + N + 2 * L * N)) ≤ ε * H / 4 := by
  have hH : 0 < H := by nlinarith
  have hL0 : 0 < L := by linarith
  have hN2 : N ^ 2 ≤ H := by
    calc N ^ 2 = N * N := sq N
      _ ≤ sH * sH := mul_le_mul hNs hNs hN0 (by linarith)
      _ = H := hsH2
  have hsHH : sH ≤ H := by nlinarith
  have hNH : N ≤ H := le_trans hNs hsHH
  have a1 : N ≤ H * L := by nlinarith
  have a2 : 2 * L * N ≤ 2 * L * H := by nlinarith
  have a3 : H ≤ H * L := by nlinarith
  have h1 : H * (H * L + N ^ 2 + N + 2 * L * N) ≤ 5 * H ^ 2 * L := by
    have : H * L + N ^ 2 + N + 2 * L * N ≤ 5 * H * L := by nlinarith
    calc H * (H * L + N ^ 2 + N + 2 * L * N) ≤ H * (5 * H * L) := by gcongr
      _ = 5 * H ^ 2 * L := by ring
  have h80 : 80 ≤ ε ^ 2 * L := by
    rw [div_le_iff₀ (by positivity)] at hL80; linarith
  have h2 : 5 * H ^ 2 * L ≤ (ε * H * L / 4) ^ 2 := by
    have e : (ε * H * L / 4) ^ 2 = (ε ^ 2 * L) * (H ^ 2 * L) / 16 := by ring
    rw [e]
    have : 0 ≤ H ^ 2 * L := by positivity
    nlinarith
  have hsq : Real.sqrt (H * (H * L + N ^ 2 + N + 2 * L * N)) ≤ ε * H * L / 4 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ε * H * L / 4)]
    exact Real.sqrt_le_sqrt (by linarith)
  calc (1 / L) * Real.sqrt (H * (H * L + N ^ 2 + N + 2 * L * N)) ≤ (1 / L) * (ε * H * L / 4) := by
        gcongr
    _ = ε * H / 4 := by field_simp

lemma duality (s : Finset ℕ) (I : ℕ → ℂ) :
    ∃ θ : ℕ → ℂ, (∀ n, ‖θ n‖ ≤ 1) ∧ ∑ n ∈ s, ‖I n‖ = ‖∑ n ∈ s, θ n * I n‖ := by
  refine ⟨fun n => if I n = 0 then 0 else star (I n) / ((‖I n‖ : ℝ) : ℂ), ?_, ?_⟩
  · intro n
    simp only
    split_ifs with h
    · simp
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.2 h)]
  · have e : ∀ n, (if I n = 0 then 0 else star (I n) / ((‖I n‖ : ℝ) : ℂ)) * I n = ((‖I n‖ : ℝ) : ℂ) := by
      intro n
      split_ifs with h
      · simp [h]
      · have hn : ((‖I n‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
        rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', div_eq_iff hn]
        push_cast; ring
    simp_rw [e]
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun n _ => norm_nonneg _)]

lemma swap_theta (s : Finset ℕ) (θ : ℕ → ℂ) (Pset : Finset ℕ) (R : ℕ → Finset ℕ) (F : ℕ → ℕ → ℂ) (H : ℕ) :
    ∑ n ∈ s, θ n * ∑ p ∈ Pset, ∑ m ∈ R p, (if n < p * m ∧ p * m ≤ n + H then F p m else 0) =
      ∑ p ∈ Pset, ∑ m ∈ R p, F p m * ∑ n ∈ s, (if n < p * m ∧ p * m ≤ n + H then θ n else 0) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> ring

lemma scale_numeric (Y H k : ℕ) (KB N q B δ Lk W c : ℝ) (hY : (0 : ℝ) ≤ Y) (hH : (0 : ℝ) ≤ H)
    (hKB : KB ≤ 4 * Y / (2 ^ k : ℝ)) (hKB0 : 0 ≤ KB) (hN0 : 0 ≤ N) (hNP : N ≤ 2 ^ k) (hNL : N ≤ 2 * 2 ^ k * Lk)
    (hqB : 0 ≤ q / B) (hqBc : q / B ≤ c / (δ * W)) (hδ : 0 ≤ δ) :
    KB * H * (Real.sqrt N + N * Real.sqrt (q / B) + Real.sqrt (8 * δ) * N) ≤
      4 * Y * H * ((1 / Real.sqrt 2) ^ k + Real.sqrt (c / (δ * W)) + Real.sqrt (8 * δ) * (2 * Lk)) := by
  have hP : (0 : ℝ) < 2 ^ k := by positivity
  have hX0 : 0 ≤ Real.sqrt N + N * Real.sqrt (q / B) + Real.sqrt (8 * δ) * N := by positivity
  have h1 : KB * H * (Real.sqrt N + N * Real.sqrt (q / B) + Real.sqrt (8 * δ) * N) ≤
      (4 * Y / 2 ^ k) * H * (Real.sqrt N + N * Real.sqrt (q / B) + Real.sqrt (8 * δ) * N) := by gcongr
  refine h1.trans ?_
  have e : (4 * Y / (2 : ℝ) ^ k) * H * (Real.sqrt N + N * Real.sqrt (q / B) + Real.sqrt (8 * δ) * N) =
      4 * Y * H * (Real.sqrt N / 2 ^ k + (N / 2 ^ k) * Real.sqrt (q / B) +
        Real.sqrt (8 * δ) * (N / 2 ^ k)) := by field_simp
  rw [e]
  gcongr
  · -- √N / 2^k ≤ (1/√2)^k
    have hs : Real.sqrt N ≤ Real.sqrt (2 ^ k) := Real.sqrt_le_sqrt hNP
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpk : (2 : ℝ) ^ k = (Real.sqrt 2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul, hs2]
    have hspos : 0 < Real.sqrt 2 ^ k := by positivity
    have e2 : Real.sqrt ((2 : ℝ) ^ k) / 2 ^ k = (1 / Real.sqrt 2) ^ k := by
      rw [hpk, Real.sqrt_sq hspos.le, div_pow, one_pow]
      field_simp
    calc Real.sqrt N / 2 ^ k ≤ Real.sqrt (2 ^ k) / 2 ^ k := by gcongr
      _ = _ := e2
  · -- (N / 2^k) √(q/B) ≤ √(c/(δW))
    have hN1 : N / 2 ^ k ≤ 1 := by rw [div_le_one hP]; exact hNP
    calc N / 2 ^ k * Real.sqrt (q / B) ≤ 1 * Real.sqrt (q / B) := by gcongr
      _ = Real.sqrt (q / B) := one_mul _
      _ ≤ Real.sqrt (c / (δ * W)) := Real.sqrt_le_sqrt hqBc
  · rw [div_le_iff₀ hP]; linarith

lemma final_numeric (ε Y H L r1 K₀ τ s8 : ℝ) (hY : 0 ≤ Y) (hH : 0 ≤ H) (hL1 : 1 ≤ L)
    (hr1 : 0 ≤ r1) (hr : r1 ≤ ε / 64) (hK : 0 ≤ K₀) (hτ0 : 0 ≤ τ) (hτ : 4 * K₀ * τ ≤ ε / 4)
    (hs8 : s8 = ε / 32) :
    Y * (ε * H / 4) + (1 / L) * (4 * Y * H * (4 * r1 + K₀ * τ + s8 * (2 * L))) ≤ ε * H * Y := by
  have hL0 : 0 < L := by linarith
  have hYH : 0 ≤ Y * H := mul_nonneg hY hH
  have e : (1 / L) * (4 * Y * H * (4 * r1 + K₀ * τ + s8 * (2 * L))) =
      (1 / L) * (4 * (Y * H) * (4 * r1 + K₀ * τ)) + 8 * (Y * H) * s8 := by
    field_simp; ring
  rw [e]
  have h1 : (1 / L) * (4 * (Y * H) * (4 * r1 + K₀ * τ)) ≤ 4 * (Y * H) * (4 * r1 + K₀ * τ) := by
    have : 0 ≤ 4 * (Y * H) * (4 * r1 + K₀ * τ) := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hL0]
    nlinarith
  have h2 : 4 * (Y * H) * (4 * r1 + K₀ * τ) ≤ (Y * H) * (ε / 4 + ε / 4) := by
    have : 4 * (4 * r1 + K₀ * τ) ≤ ε / 4 + ε / 4 := by nlinarith
    nlinarith
  rw [hs8]
  nlinarith

lemma tau_bound (c δ W ε K₀ : ℝ) (hc : 0 < c) (hδ : 0 < δ) (hε : 0 < ε) (hK0 : 0 ≤ K₀)
    (hW : c * (16 * K₀ + 1) ^ 2 / (δ * ε ^ 2) ≤ W) : 4 * K₀ * Real.sqrt (c / (δ * W)) ≤ ε / 4 := by
  have hA : 0 < c * (16 * K₀ + 1) ^ 2 / (δ * ε ^ 2) := by positivity
  have hW0 : 0 < W := lt_of_lt_of_le hA hW
  have h1 : c / (δ * W) ≤ (ε / (16 * K₀ + 1)) ^ 2 := by
    rw [div_le_iff₀ (by positivity), div_pow]
    rw [div_le_iff₀ (by positivity)] at hW
    field_simp
    nlinarith
  have h2 : Real.sqrt (c / (δ * W)) ≤ ε / (16 * K₀ + 1) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ε / (16 * K₀ + 1))]; exact Real.sqrt_le_sqrt h1
  calc 4 * K₀ * Real.sqrt (c / (δ * W)) ≤ 4 * K₀ * (ε / (16 * K₀ + 1)) := by gcongr
    _ ≤ ε / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith

lemma qB_bound (q B δ H W c P : ℝ) (hB : 0 < B) (hδ : 0 < δ) (hW : 0 < W) (hq : 0 ≤ q)
    (hqW : q ≤ H / W) (hP : 0 < P) (hBlow : δ * H / (2 * P) ≤ B) (hPc : 2 * P ≤ c) :
    q / B ≤ c / (δ * W) := by
  rw [div_le_div_iff₀ hB (by positivity)]
  rw [le_div_iff₀ hW] at hqW
  rw [div_le_iff₀ (by positivity)] at hBlow
  have h1 : q * (δ * W) ≤ δ * H := by nlinarith
  have h2 : δ * H ≤ c * B := by nlinarith
  linarith

/-! ## Minor arcs -/

set_option maxHeartbeats 1000000 in
theorem minor_arcs : ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y →
    ∀ g : ℕ → ℂ, g 1 = 1 → (∀ m n : ℕ, g (m * n) = g m * g n) → (∀ n : ℕ, ‖g n‖ ≤ 1) →
    ∀ (α : ℝ) (a : ℤ) (q : ℕ), Int.gcd a q = 1 →
      Real.log H ^ (3 / 2 : ℝ) < q → (q : ℝ) ≤ H / Real.log H ^ (3 / 2 : ℝ) →
      |(q : ℝ) * α - a| ≤ Real.log H ^ (3 / 2 : ℝ) / H →
      ∑ n ∈ Finset.Ico Y (2 * Y),
        ‖∑ j ∈ Finset.Icc 1 H, g (n + j) * Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖ ≤
        ε * H * Y := by
  intro ε₀ hε₀
  set ε := min ε₀ 1 with hεdef
  have hε : 0 < ε := lt_min hε₀ one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεε : ε ≤ ε₀ := min_le_left _ _
  suffices hsuff : ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y →
    ∀ g : ℕ → ℂ, g 1 = 1 → (∀ m n : ℕ, g (m * n) = g m * g n) → (∀ n : ℕ, ‖g n‖ ≤ 1) →
    ∀ (α : ℝ) (a : ℤ) (q : ℕ), Int.gcd a q = 1 →
      Real.log H ^ (3 / 2 : ℝ) < q → (q : ℝ) ≤ H / Real.log H ^ (3 / 2 : ℝ) →
      |(q : ℝ) * α - a| ≤ Real.log H ^ (3 / 2 : ℝ) / H →
      ∑ n ∈ Finset.Ico Y (2 * Y),
        ‖∑ j ∈ Finset.Icc 1 H, g (n + j) * Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖ ≤
        ε * H * Y by
    obtain ⟨H₀, hH₀⟩ := hsuff
    refine ⟨H₀, fun H hH => ?_⟩
    obtain ⟨Y₀, hY₀⟩ := hH₀ H hH
    refine ⟨Y₀, fun Y hY g hg1 hmul hb α a q hcop hWq hqW hα => ?_⟩
    refine (hY₀ Y hY g hg1 hmul hb α a q hcop hWq hqW hα).trans ?_
    have : (0 : ℝ) ≤ H * Y := by positivity
    nlinarith
  set δ : ℝ := ε ^ 2 / 8192 with hδ
  have hδ0 : 0 < δ := by positivity
  have hs8 : Real.sqrt (8 * δ) = ε / 32 := by
    rw [hδ, show 8 * (ε ^ 2 / 8192) = (ε / 32) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have hs2 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set r := 1 / Real.sqrt 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; exact hs2
  obtain ⟨k₁, hk₁⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 64) hr1
  obtain ⟨k₂, hK⟩ := recip_large (2 ^ k₁) (max 1 (80 / ε ^ 2))
  set Pset := (Ico (2 ^ k₁) (2 ^ k₂)).filter Nat.Prime with hPset
  set L := ∑ p ∈ Pset, (1 : ℝ) / p with hLdef
  have hL : max 1 (80 / ε ^ 2) ≤ L := by
    refine hK.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ico, hPset] at hp ⊢
    exact ⟨⟨hp.1.1, lt_of_lt_of_le hp.1.2 (Nat.lt_two_pow_self).le⟩, hp.2⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hL80 : 80 / ε ^ 2 ≤ L := le_trans (le_max_right _ _) hL
  have hL0 : 0 < L := by linarith
  have hPprime : ∀ p ∈ Pset, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
  have hPpos : ∀ p ∈ Pset, 0 < p := fun p hp => (hPprime p hp).pos
  set K₀ : ℕ := k₂ - k₁ with hK₀
  set c : ℝ := 2 ^ (k₂ + 1) with hc
  have hc1 : 1 ≤ c := one_le_pow₀ (by norm_num)
  set C₀ : ℝ := c * (16 * K₀ + 1) ^ 2 / (δ * ε ^ 2) + c with hC₀
  set C₁ : ℝ := c / δ + c + 1 with hC₁
  obtain ⟨H₀, hH₀⟩ := eventually_W C₀ C₁
  refine ⟨H₀, fun H hH => ⟨H, fun Y hY g hg1 hmul hb α a q hcop hWq hqW hα => ?_⟩⟩
  obtain ⟨hWC, hWs, hCs, hW1⟩ := hH₀ H hH
  set W := Real.log H ^ (3 / 2 : ℝ) with hW
  set sH := Real.sqrt (H : ℝ) with hsH
  have hcδ : 0 ≤ c / δ := by positivity
  have hsH1 : 1 ≤ sH := by linarith
  have hHpos : (0 : ℝ) < H := by
    by_contra hcon; push_neg at hcon
    have : sH = 0 := Real.sqrt_eq_zero'.2 hcon
    linarith
  have hsH2 : sH * sH = H := Real.mul_self_sqrt hHpos.le
  have hcW : c ≤ W := by
    have : 0 ≤ c * (16 * K₀ + 1) ^ 2 / (δ * ε ^ 2) := by positivity
    linarith
  have hqr : (0 : ℝ) < q := by linarith
  have hq0 : 0 < q := by exact_mod_cast hqr
  have hβ : |α - a / q| ≤ W / (q * H) := by
    have e : (q : ℝ) * α - a = q * (α - a / q) := by field_simp
    rw [e, abs_mul, abs_of_pos hqr] at hα
    rw [le_div_iff₀ (by positivity)]
    calc |α - a / q| * (q * H) = (q * |α - a / q|) * H := by ring
      _ ≤ (W / H) * H := by gcongr
      _ = W := by field_simp
  have hcs : c ≤ sH := by linarith
  have hcWH : c * W ≤ H := by
    calc c * W ≤ sH * sH := mul_le_mul hcs hWs (by linarith) (by linarith)
      _ = H := hsH2
  have hδH : c ≤ δ * H := by
    have h1 : c ≤ δ * sH := by
      have : c / δ ≤ sH := by linarith
      rwa [div_le_iff₀ hδ0, mul_comm] at this
    calc c ≤ δ * sH := h1
      _ = δ * sH * 1 := (mul_one _).symm
      _ ≤ δ * sH * sH := by gcongr
      _ = δ * H := by rw [mul_assoc, hsH2]
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by norm_num)]
    nlinarith
  have hHY : H ≤ Y := hY
  -- size of the prime set
  have hNc : (Pset.card : ℝ) ≤ c := by
    have h1 : Pset ⊆ range (2 ^ k₂) := by
      intro p hp
      simp only [hPset, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hp ⊢
      exact hp.1.2
    have h2 : (Pset.card : ℝ) ≤ (2 ^ k₂ : ℕ) := by
      exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_range _).le
    have h3 : ((2 ^ k₂ : ℕ) : ℝ) ≤ c := by
      rw [hc]; push_cast; exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
    linarith
  -- Turán–Kubilius error
  have hTK : ∀ n : ℕ,
      ‖∑ j ∈ Icc 1 H, g (n + j) * Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ)) -
        (1 / ((L : ℝ) : ℂ)) * ∑ j ∈ Icc 1 H, (∑ p ∈ Pset, (if p ∣ n + j then (1 : ℂ) else 0)) *
          g (n + j) * Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖ ≤ ε * H / 4 := by
    intro n
    refine (tk_pointwise g hb Pset hPprime hL0 n H α).trans ?_
    exact tk_numeric ε H L _ sH hε hL1 hL80 (Nat.cast_nonneg _) (le_trans hNc hcs) hsH1 hsH2
  -- dyadic scales
  have hcond : ∀ k, k < k₂ → 2 * ((2 ^ k : ℕ) : ℝ) ≤ δ * H := by
    intro k hk
    have : 2 * ((2 ^ k : ℕ) : ℝ) ≤ c := by
      rw [hc]; push_cast
      calc 2 * (2 : ℝ) ^ k = 2 ^ (k + 1) := by ring
        _ ≤ 2 ^ (k₂ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hsc := fun k (hk : k < k₂) => scale_arith Y H (2 ^ k) (by positivity) δ hδ0 hδ1 hHY (hcond k hk)
  have hlog : ∀ p ∈ Pset, k₁ ≤ Nat.log 2 p ∧ Nat.log 2 p < k₂ ∧ 2 ^ Nat.log 2 p ≤ p ∧
      p < 2 * 2 ^ Nat.log 2 p := by
    intro p hp
    have hp' := Finset.mem_filter.1 hp
    rw [Finset.mem_Ico] at hp'
    have hp0 : p ≠ 0 := (hp'.2).ne_zero
    refine ⟨Nat.le_log_of_pow_le one_lt_two hp'.1.1, Nat.log_lt_of_lt_pow hp0 hp'.1.2,
      Nat.pow_log_le_self 2 hp0, ?_⟩
    have := Nat.lt_pow_succ_log_self one_lt_two p
    rw [pow_succ] at this; linarith
  set R : ℕ → Finset ℕ := fun p => Ioc (Y / (2 * 2 ^ Nat.log 2 p))
    (Y / (2 * 2 ^ Nat.log 2 p) + (((2 * Y + H) / 2 ^ Nat.log 2 p) /
      ⌊δ * H / ((2 ^ Nat.log 2 p : ℕ) : ℝ)⌋₊ + 1) * ⌊δ * H / ((2 ^ Nat.log 2 p : ℕ) : ℝ)⌋₊) with hRdef
  have hR : ∀ n ∈ Ico Y (2 * Y), ∀ p ∈ Pset, ∀ m, n < p * m → p * m ≤ n + H → m ∈ R p := by
    intro n hn p hp m h1 h2
    obtain ⟨_, hk2, hp1, hp2⟩ := hlog p hp
    exact (hsc _ hk2).2.2.2.2 p hp1 hp2 n hn m h1 h2
  -- pointwise reduction to the bilinear form
  have hSn : ∀ n ∈ Ico Y (2 * Y),
      ‖∑ j ∈ Icc 1 H, g (n + j) * Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖ ≤
        ε * H / 4 + (1 / L) * ‖∑ p ∈ Pset, ∑ m ∈ R p, (if n < p * m ∧ p * m ≤ n + H then
          g p * g m * Complex.exp (2 * Real.pi * Complex.I * α * ((p * m : ℕ) : ℂ)) else 0)‖ := by
    intro n hn
    have hid := omega_identity g hmul Pset hPpos n H α R (hR n hn)
    have h1 := hTK n
    rw [hid] at h1
    set Sn := ∑ j ∈ Icc 1 H, g (n + j) * Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))
    set In := ∑ p ∈ Pset, ∑ m ∈ R p, (if n < p * m ∧ p * m ≤ n + H then
          g p * g m * Complex.exp (2 * Real.pi * Complex.I * α * ((p * m : ℕ) : ℂ)) else 0)
    set X := (1 / ((L : ℝ) : ℂ)) * (Complex.exp (-(2 * Real.pi * Complex.I * α * (n : ℂ))) * In)
    have hX : ‖X‖ = (1 / L) * ‖In‖ := by
      have he : ‖Complex.exp (-(2 * Real.pi * Complex.I * α * (n : ℂ)))‖ = 1 := by
        rw [show -(2 * Real.pi * Complex.I * α * (n : ℂ)) = ((-(2 * Real.pi * α * n)) : ℝ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, he, one_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hL0]
    calc ‖Sn‖ = ‖(Sn - X) + X‖ := by rw [sub_add_cancel]
      _ ≤ ‖Sn - X‖ + ‖X‖ := norm_add_le _ _
      _ ≤ ε * H / 4 + (1 / L) * ‖In‖ := by rw [hX]; linarith
  -- duality
  set I : ℕ → ℂ := fun n => ∑ p ∈ Pset, ∑ m ∈ R p, (if n < p * m ∧ p * m ≤ n + H then
      g p * g m * Complex.exp (2 * Real.pi * Complex.I * α * ((p * m : ℕ) : ℂ)) else 0) with hIdef
  obtain ⟨θ, hθ1, hθ⟩ := duality (Ico Y (2 * Y)) I
  set Θ : ℕ → ℂ := fun x => ∑ n ∈ Ico Y (2 * Y), (if n < x ∧ x ≤ n + H then θ n else 0) with hΘdef
  have hsw := swap_theta (Ico Y (2 * Y)) θ Pset R
    (fun p m => g p * g m * Complex.exp (2 * Real.pi * Complex.I * α * ((p * m : ℕ) : ℂ))) H
  have hmaps : ∀ p ∈ Pset, Nat.log 2 p ∈ Ico k₁ k₂ := fun p hp =>
    Finset.mem_Ico.2 ⟨(hlog p hp).1, (hlog p hp).2.1⟩
  set τ := Real.sqrt (c / (δ * W)) with hτ
  set Lk : ℕ → ℝ := fun k => ∑ p ∈ Pset.filter (fun p => Nat.log 2 p = k), (1 : ℝ) / p with hLk
  have hscale : ∀ k ∈ Ico k₁ k₂,
      ‖∑ p ∈ Pset.filter (fun p => Nat.log 2 p = k), ∑ m ∈ Ioc (Y / (2 * 2 ^ k))
        (Y / (2 * 2 ^ k) + (((2 * Y + H) / 2 ^ k) / ⌊δ * H / ((2 ^ k : ℕ) : ℝ)⌋₊ + 1) *
          ⌊δ * H / ((2 ^ k : ℕ) : ℝ)⌋₊),
        g p * g m * Complex.exp (2 * Real.pi * Complex.I * α * ((p * m : ℕ) : ℂ)) * Θ (p * m)‖ ≤
      4 * Y * H * ((1 / Real.sqrt 2) ^ k + τ + Real.sqrt (8 * δ) * (2 * Lk k)) := by
    intro k hk
    have hk2 : k < k₂ := (Finset.mem_Ico.1 hk).2
    obtain ⟨hB0, hPB, hBlow, hKB, -⟩ := hsc k hk2
    set Bk := ⌊δ * H / ((2 ^ k : ℕ) : ℝ)⌋₊ with hBk
    set Q := Pset.filter (fun p => Nat.log 2 p = k) with hQdef
    have hQ : ∀ p ∈ Q, 2 ^ k ≤ p ∧ p < 2 * 2 ^ k := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      have := hlog p hp1
      rw [hp2] at this
      exact ⟨this.2.2.1, this.2.2.2⟩
    have hck : (2 : ℝ) * 2 ^ k ≤ c := by
      rw [hc]
      calc 2 * (2 : ℝ) ^ k = 2 ^ (k + 1) := by ring
        _ ≤ 2 ^ (k₂ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hPq : 2 ^ k ≤ q := by
      have : ((2 ^ k : ℕ) : ℝ) < q := by push_cast; linarith [pow_pos (two_pos : (0:ℝ) < 2) k]
      exact_mod_cast this.le
    have hβk : |α - a / q| * ((2 ^ k : ℕ) : ℝ) ≤ 1 / (2 * q) := by
      push_cast
      have h1 : |α - a / q| * 2 ^ k ≤ W / (q * H) * 2 ^ k := by gcongr
      have h2 : W / (q * H) * 2 ^ k ≤ 1 / (2 * q) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hW0 : (0 : ℝ) ≤ W := by linarith
        have h3 : W * (2 * 2 ^ k) ≤ W * c := mul_le_mul_of_nonneg_left hck hW0
        have h4 : W * 2 ^ k * 2 ≤ H := by linarith [mul_comm c W]
        calc W * 2 ^ k * (2 * q) = q * (W * 2 ^ k * 2) := by ring
          _ ≤ q * H := mul_le_mul_of_nonneg_left h4 hqr.le
          _ = 1 * (q * H) := by ring
      linarith
    have hb' := scale_bound g hb α a q hq0 hcop Q (2 ^ k) hQ hPq hβk Θ H (theta_bound θ hθ1 Y H)
      (theta_lip θ hθ1 Y H) (Y / (2 * 2 ^ k)) (((2 * Y + H) / 2 ^ k) / Bk + 1) Bk hB0 δ hδ0.le hPB
    refine hb'.trans ?_
    have hBr : (0 : ℝ) < Bk := by exact_mod_cast hB0
    have hNP : (Q.card : ℝ) ≤ 2 ^ k := by
      have hsub : Q ⊆ Ico (2 ^ k) (2 * 2 ^ k) := by
        intro p hp; rw [Finset.mem_Ico]; exact hQ p hp
      have := Finset.card_le_card hsub
      rw [Nat.card_Ico, show 2 * 2 ^ k - 2 ^ k = 2 ^ k by omega] at this
      exact_mod_cast this
    have hNL : (Q.card : ℝ) ≤ 2 * 2 ^ k * Lk k := by
      have : ∀ p ∈ Q, (1 : ℝ) / (2 * 2 ^ k) ≤ 1 / p := by
        intro p hp
        have h1 : (0 : ℝ) < p := by exact_mod_cast (hPpos p (Finset.mem_filter.1 hp).1)
        have h2 : (p : ℝ) ≤ 2 * 2 ^ k := by exact_mod_cast (hQ p hp).2.le
        gcongr
      have h := Finset.sum_le_sum this
      rw [Finset.sum_const, nsmul_eq_mul] at h
      have hpos : (0 : ℝ) < 2 * 2 ^ k := by positivity
      simp only [hLk]
      rw [mul_one_div, div_le_iff₀ hpos] at h
      linarith
    have hqBc : (q : ℝ) / Bk ≤ c / (δ * W) := by
      have hBlow' : δ * H / (2 * 2 ^ k) ≤ Bk := by push_cast at hBlow; exact hBlow
      exact qB_bound q Bk δ H W c (2 ^ k) hBr hδ0 (by linarith) hqr.le hqW (by positivity) hBlow' hck
    have hKB' : (((((2 * Y + H) / 2 ^ k) / Bk + 1) * Bk : ℕ) : ℝ) ≤ 4 * Y / (2 : ℝ) ^ k := by
      push_cast at hKB ⊢; exact hKB
    exact scale_numeric Y H k _ _ q Bk δ (Lk k) W c (Nat.cast_nonneg _) (Nat.cast_nonneg _) hKB'
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hNP hNL (by positivity) hqBc hδ0.le
  -- combine everything
  have hYr : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have hHr : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hsumI : ∑ n ∈ Ico Y (2 * Y), ‖I n‖ ≤
      4 * Y * H * (4 * r ^ k₁ + K₀ * τ + Real.sqrt (8 * δ) * (2 * L)) := by
    rw [hθ, hsw, ← Finset.sum_fiberwise_of_maps_to hmaps]
    have hR' : ∀ k ∈ Ico k₁ k₂, ∀ p ∈ Pset.filter (fun p => Nat.log 2 p = k), R p = Ioc (Y / (2 * 2 ^ k))
        (Y / (2 * 2 ^ k) + (((2 * Y + H) / 2 ^ k) / ⌊δ * H / ((2 ^ k : ℕ) : ℝ)⌋₊ + 1) *
          ⌊δ * H / ((2 ^ k : ℕ) : ℝ)⌋₊) := by
      intro k _ p hp
      rw [hRdef]; simp only [(Finset.mem_filter.1 hp).2]
    calc ‖∑ k ∈ Ico k₁ k₂, ∑ p ∈ Pset.filter (fun p => Nat.log 2 p = k), ∑ m ∈ R p,
          g p * g m * Complex.exp (2 * Real.pi * Complex.I * α * ((p * m : ℕ) : ℂ)) *
            ∑ n ∈ Ico Y (2 * Y), (if n < p * m ∧ p * m ≤ n + H then θ n else 0)‖
        ≤ ∑ k ∈ Ico k₁ k₂, 4 * Y * H * ((1 / Real.sqrt 2) ^ k + τ + Real.sqrt (8 * δ) * (2 * Lk k)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          have := hscale k hk
          refine le_trans (le_of_eq ?_) this
          congr 1
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [hR' k hk p hp]
      _ = 4 * Y * H * (∑ k ∈ Ico k₁ k₂, (1 / Real.sqrt 2) ^ k + K₀ * τ +
            Real.sqrt (8 * δ) * (2 * ∑ k ∈ Ico k₁ k₂, Lk k)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
            Nat.card_Ico, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 4 * Y * H * (4 * r ^ k₁ + K₀ * τ + Real.sqrt (8 * δ) * (2 * L)) := by
          have hLsum : ∑ k ∈ Ico k₁ k₂, Lk k = L := by
            simp only [hLk]; exact Finset.sum_fiberwise_of_maps_to hmaps _
          rw [hLsum]
          gcongr
          exact geom_scales k₁ k₂
  calc ∑ n ∈ Finset.Ico Y (2 * Y),
        ‖∑ j ∈ Finset.Icc 1 H, g (n + j) * Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖
      ≤ ∑ n ∈ Finset.Ico Y (2 * Y), (ε * H / 4 + (1 / L) * ‖I n‖) := Finset.sum_le_sum hSn
    _ = Y * (ε * H / 4) + (1 / L) * ∑ n ∈ Ico Y (2 * Y), ‖I n‖ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← Finset.mul_sum,
          show 2 * Y - Y = Y by omega]
    _ ≤ Y * (ε * H / 4) + (1 / L) * (4 * Y * H * (4 * r ^ k₁ + K₀ * τ + Real.sqrt (8 * δ) * (2 * L))) :=
        by have := mul_le_mul_of_nonneg_left hsumI (show (0 : ℝ) ≤ 1 / L by positivity); linarith
    _ ≤ ε * H * Y := by
        apply final_numeric ε Y H L (r ^ k₁) K₀ τ (Real.sqrt (8 * δ)) hYr hHr hL1 (by positivity)
          hk₁.le (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
        · exact tau_bound c δ W ε K₀ (by linarith) hδ0 hε (Nat.cast_nonneg _) (by linarith)
        · exact hs8

end Erdos67MinorArcs

theorem OMA.solution : OMA.R_Erdos67_erdos_67_R1_H1_R1_H1_R1.H2 :=
  Erdos67MinorArcs.minor_arcs
