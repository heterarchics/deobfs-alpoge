import Proofs.nonarchimedean_ball_topology

noncomputable section
namespace bounded_height_framework.valuation_derivation_framework
open bounded_height_framework.derivation_valuation_complex Classical
namespace valuation_approximation_graph

theorem gamma_decomposition_from_lex_pair (x : Γ) (hx : x ≠ 0) :
    x = ((Multiplicative.ofAdd (toLex (log_cubed_bound x, -valuation_int_part x)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  unfold log_cubed_bound valuation_int_part
  rw [dif_neg hx, dif_neg hx, neg_neg]
  conv_lhs => rw [← WithZero.coe_unzero hx]
  rfl

theorem real_component_of_lex_construction (r : ℝ) (n : ℤ) :
    log_cubed_bound ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold log_cubed_bound
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem integer_component_of_lex_construction (r : ℝ) (n : ℤ) :
    valuation_int_part ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold valuation_int_part
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem components_additive_under_multiplication {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y ∧ valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y := by
  rw [gamma_decomposition_from_lex_pair x hx, gamma_decomposition_from_lex_pair y hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, real_component_of_lex_construction, integer_component_of_lex_construction]
  exact ⟨trivial, by ring⟩

theorem order_characterization_via_components {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ log_cubed_bound x < log_cubed_bound y ∨ (log_cubed_bound x = log_cubed_bound y ∧ valuation_int_part y ≤ valuation_int_part x) := by
  rw [gamma_decomposition_from_lex_pair x hx, gamma_decomposition_from_lex_pair y hy, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  simp only [real_component_of_lex_construction, integer_component_of_lex_construction, neg_le_neg_iff]

theorem identity_has_trivial_components : log_cubed_bound 1 = 0 ∧ valuation_int_part 1 = 0 := by
  have h : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h, real_component_of_lex_construction, integer_component_of_lex_construction]
  simp

theorem valuation_functions_zero_at_zero : log_cubed_bound 0 = 0 ∧ valuation_int_part 0 = 0 := by
  unfold log_cubed_bound valuation_int_part
  simp

theorem sign_characterization_via_opaque_functions {x : Γ} (hx : x ≠ 0) (h0 : log_cubed_bound x = 0) : x ≤ 1 ↔ 0 ≤ valuation_int_part x := by
  rw [order_characterization_via_components hx one_ne_zero, identity_has_trivial_components.1, identity_has_trivial_components.2, h0]
  simp

theorem both_opaque_functions_zero_implies_one {x : Γ} (hx : x ≠ 0) (h0 : log_cubed_bound x = 0) (h1 : valuation_int_part x = 0) : x = 1 := by
  rw [gamma_decomposition_from_lex_pair x hx, h0, h1, neg_zero]
  rfl

theorem valuation_near_one_implies_unit_valuation {F : Type} [Field F] (v : Valuation F Γ) {x : F} (h : v (x - 1) < 1) :
    v x = 1 := by
  have e : x = (x - 1) + 1 := by ring
  rw [e, Valuation.map_add_eq_of_lt_right v (by rw [map_one]; exact h), map_one]


theorem aeval_factorization_alg_closed {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (z : F)
    (P : Polynomial K) : Polynomial.aeval z P =
      algebraMap K F P.leadingCoeff * (P.roots.map fun α => z - algebraMap K F α).prod := by
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))]
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun α _ => ?_
  simp


theorem derivation_valuation_on_algebra_map_valuation_approximation_graph {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : valuation_family_structure D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : t ≠ 0) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 ∧
      log_cubed_bound (H.v a ρ (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  refine ⟨?_, H.norm a ρ t⟩
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact ht

theorem derivation_valuation_strictly_monotone {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : valuation_family_structure D z c) (a ρ : PadicAlgCl p) {s t : PadicAlgCl p} (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact absurd h (not_lt.2 (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact lt_of_le_of_ne zero_le' (derivation_valuation_on_algebra_map_valuation_approximation_graph H a ρ ht).1.symm
  rw [← not_le]
  intro hle
  rw [order_characterization_via_components (derivation_valuation_on_algebra_map_valuation_approximation_graph H a ρ ht).1 (derivation_valuation_on_algebra_map_valuation_approximation_graph H a ρ hs).1,
    (derivation_valuation_on_algebra_map_valuation_approximation_graph H a ρ ht).2, (derivation_valuation_on_algebra_map_valuation_approximation_graph H a ρ hs).2] at hle
  have := Real.log_lt_log (norm_pos_iff.2 hs) h
  rcases hle with hle | ⟨hle, -⟩ <;> linarith

theorem padic_algcl_prime_norm_valuation_approximation_graph (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  simp

theorem power_inequality_to_log_inequality (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    t ^ q.den < (p : ℝ) ^ q.num ↔ Real.log t < q * Real.log p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (pow_pos ht _) (zpow_pos hp _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, lt_div_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem log_inequality_to_power_inequality (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    (p : ℝ) ^ q.num < t ^ q.den ↔ q * Real.log p < Real.log t := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (zpow_pos hp _) (pow_pos ht _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, div_lt_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem dense_norms_in_padic_algcl (p : ℕ) [Fact p.Prime] (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    ∃ ρ : PadicAlgCl p, x < ‖ρ‖ ∧ ‖ρ‖ < y := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have ring_equiv_mul_div_identity : 0 < Real.log p := Real.log_pos hp1
  have hy : 0 < y := hx.trans hxy
  obtain ⟨q, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := exists_rat_btwn
    ((div_lt_div_iff_of_pos_right ring_equiv_mul_div_identity).2 (Real.log_lt_log hx hxy))
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (((p : PadicAlgCl p)⁻¹) ^ q.num) q.den_pos
  have hnorm : ‖ρ‖ ^ q.den = (p : ℝ) ^ q.num := by
    rw [← norm_pow, hρ, norm_zpow, norm_inv, padic_algcl_prime_norm_valuation_approximation_graph, inv_inv]
  refine ⟨ρ, lt_of_pow_lt_pow_left₀ q.den (norm_nonneg _) ?_,
    lt_of_pow_lt_pow_left₀ q.den hy.le ?_⟩
  · rw [hnorm, power_inequality_to_log_inequality p q x hx]
    exact (div_lt_iff₀ ring_equiv_mul_div_identity).1 integral_valued_implies_bounded_denominator
  · rw [hnorm, log_inequality_to_power_inequality p q y hy]
    exact (lt_div_iff₀ ring_equiv_mul_div_identity).1 norm_inv_two_rat_le_one


section Germ
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
  (H : extended_valuation_family l D z c) {a ρ : PadicAlgCl p} (h : good_sequence_properties c a ρ) (o : Bool)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem valuation_nonzero_on_nonzero (v : Valuation F Γ) {g : F} (hg : g ≠ 0) : v g ≠ 0 := by rwa [Ne, Valuation.zero_iff]

theorem valuation_order_via {g k : F} {σ : K} (hk : k ≠ 0) (hg : g ≠ 0) :
    H.v a σ k < H.v a σ g ↔ log_cubed_bound (H.v a σ k) < log_cubed_bound (H.v a σ g) := by
  rw [← not_le, order_characterization_via_components (valuation_nonzero_on_nonzero _ hg) (valuation_nonzero_on_nonzero _ hk), H.real, H.real]
  constructor
  · intro h; by_contra h'; exact h ((not_lt.1 h').lt_or_eq.imp id fun e => ⟨e, le_rfl⟩)
  · rintro h (h' | h') <;> linarith [h'] <;> linarith [h'.1]

include h in
theorem derivation_valuation_shift_formula (α : K) : H.v a ρ (z - ι α) = H.v a ρ (ι (if ‖α - a‖ ≤ ‖ρ‖ then ρ else α - a)) := by
  have hρ : ι ρ ≠ 0 := by simpa using h.2.1
  have lo : ∀ β : K, H.v a ρ (ι ρ) ≤ H.v a ρ (z - ι β) := fun β => by
    have e := H.iterated_derivation_evaluation a ρ h (Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β))
    have e' : Polynomial.aeval ((z - ι a) / ι ρ) (Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β)) =
        z - ι β := by simp; field_simp; ring
    have c1 : (Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β)).coeff 1 = ρ := by
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
    rw [← e', e]
    refine le_trans (le_of_eq (by rw [c1])) (Finset.le_sup (f := fun n => H.v a ρ (ι
      ((Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β)).coeff n))) (b := 1) ?_)
    rw [Polynomial.mem_support_iff, c1]; exact h.2.1
  have s : H.v a ρ (z - ι a) = H.v a ρ (ι ρ) := by
    have e := H.iterated_derivation_evaluation a ρ h Polynomial.X
    rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
      map_one, map_one, map_div₀] at e
    exact (div_eq_one_iff_eq (valuation_nonzero_on_nonzero _ hρ)).1 e
  have e : z - ι α = (z - ι a) - ι (α - a) := by rw [map_sub]; ring
  split_ifs with hα
  · refine le_antisymm ?_ (lo α)
    rw [e]
    refine (Valuation.map_sub _ _ _).trans (max_le s.le (not_lt.1 fun hlt => ?_))
    have h0 : α - a ≠ 0 := fun h0 => by simp [h0] at hlt
    rw [valuation_order_via H hρ ((map_ne_zero _).2 h0), H.norm, H.norm] at hlt
    exact absurd (Real.log_le_log (norm_pos_iff.2 h0) hα) (not_le.2 hlt)
  · rw [e, Valuation.map_sub_eq_of_lt_right _ (s ▸ derivation_valuation_strictly_monotone H.tovaluation_family_structure a ρ (not_le.1 hα))]

include H h in
theorem z_minus_embedding_nonzero (α : K) : z - ι α ≠ 0 := fun e => by
  have := derivation_valuation_shift_formula H h α
  rw [e, map_zero, eq_comm, Valuation.zero_iff, map_eq_zero] at this
  split_ifs at this with hα
  · exact h.2.1 this
  · exact hα (by simp [this])

include h in
theorem ite_one_zero (M : F → Prop) (m1 : ∀ t : K, t ≠ 0 → M (ι t)) (max_val_second_pair : ∀ α : K, M (z - ι α))
    (implication_chain_2 : ∀ x, (∀ b σ, good_sequence_properties c b σ → H.v b σ (x - 1) < 1) → M x)
    (galois_division_valuation : ∀ x y, x ≠ 0 → y ≠ 0 → M x → M y → M (x * y)) (transfer_integral_closure : ∀ x, x ≠ 0 → M x → M x⁻¹) (g : F) (hg : g ≠ 0) :
    M g := by
  have ms : ∀ s : Multiset K, (s.map fun α => z - ι α).prod ≠ 0 ∧ M (s.map fun α => z - ι α).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simpa using m1 1 one_ne_zero
    | cons α s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact ⟨mul_ne_zero (z_minus_embedding_nonzero H h α) ih.1, galois_division_valuation _ _ (z_minus_embedding_nonzero H h α) ih.1 (max_val_second_pair α) ih.2⟩
  have mp : ∀ P : Polynomial K, Polynomial.aeval z P ≠ 0 → M (Polynomial.aeval z P) := fun P hP => by
    have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 fun e => hP (by simp [e])
    rw [aeval_factorization_alg_closed]
    exact galois_division_valuation _ _ (by simpa using hl) (ms _).1 (m1 _ hl) (ms _).2
  obtain ⟨P, Q, h1, -⟩ := H.split g hg
  have hx : g * Polynomial.aeval z Q / Polynomial.aeval z P ≠ 0 := fun e => by
    have := h1 a ρ h
    simp [e] at this
  have hP : Polynomial.aeval z P ≠ 0 := fun e => hx (by simp [e])
  have hQ : Polynomial.aeval z Q ≠ 0 := fun e => hx (by simp [e])
  have := galois_division_valuation _ _ (mul_ne_zero hx hP) (inv_ne_zero hQ) (galois_division_valuation _ _ hx hP (implication_chain_2 _ h1) (mp P hP)) (transfer_integral_closure _ hQ (mp Q hQ))
  rwa [div_mul_cancel₀ _ hP, mul_inv_cancel_right₀ hQ] at this

def set_indicator_representation (c a ρ : K) (o : Bool) (P : K → Prop) : Prop := ∃ ε > (0 : ℝ), ∀ σ, good_sequence_properties c a σ →
  (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) → |Real.log ‖σ‖ - Real.log ‖ρ‖| < ε → P σ

variable {o} in
theorem set_indicator_representation.ramsey_and {P P' : K → Prop} (h1 : set_indicator_representation c a ρ o P) (h2 : set_indicator_representation c a ρ o P') : set_indicator_representation c a ρ o fun σ => P σ ∧ P' σ := by
  obtain ⟨ε, e, h1⟩ := h1
  obtain ⟨ε', e', h2⟩ := h2
  exact ⟨min ε ε', lt_min e e', fun σ x y t =>
    ⟨h1 σ x y (t.trans_le (min_le_left _ _)), h2 σ x y (t.trans_le (min_le_right _ _))⟩⟩

variable {o} in
include h in
theorem set_indicator_representation.eventually_near_rho_witness {P : K → Prop} (h1 : set_indicator_representation c a ρ o P) :
    ∃ σ, good_sequence_properties c a σ ∧ 0 < |Real.log ‖σ‖ - Real.log ‖ρ‖| ∧ P σ := by
  obtain ⟨ε, e, h1⟩ := h1
  have sum_three_permuted_u_equals_one : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have e1 : 1 < Real.exp ε := Real.one_lt_exp_iff.2 e
  cases o
  · have hc : (if ‖c‖ < ‖a‖ then 0 else ‖c‖) < ‖ρ‖ := by
      split_ifs with h'
      exacts [sum_three_permuted_u_equals_one, (lt_max_iff.1 h.2.2.2).resolve_left h']
    have q0 : 0 < ‖ρ‖ / Real.exp ε := by positivity
    obtain ⟨σ, s1, s2⟩ := dense_norms_in_padic_algcl p _ _ (lt_max_of_lt_left q0) (max_lt (div_lt_self sum_three_permuted_u_equals_one e1) hc)
    rw [max_lt_iff] at s1
    have s0 := q0.trans s1.1
    have l1 := Real.log_lt_log s0 s2
    have height_2_decomposition := Real.log_lt_log q0 s1.1
    rw [Real.log_div sum_three_permuted_u_equals_one.ne' (Real.exp_ne_zero _), Real.log_exp] at height_2_decomposition
    have ad : good_sequence_properties c a σ := ⟨h.1, norm_pos_iff.1 s0, s2.trans h.2.2.1, by
      have := s1.2
      split_ifs at this with h'
      exacts [lt_max_of_lt_left h', lt_max_of_lt_right this]⟩
    exact ⟨σ, ad, abs_pos.2 (by linarith), h1 σ ad (by simpa using s2) (abs_lt.2 ⟨by linarith, by linarith⟩)⟩
  · obtain ⟨σ, s1, s2⟩ := dense_norms_in_padic_algcl p _ _ sum_three_permuted_u_equals_one (lt_min h.2.2.1 (lt_mul_of_one_lt_right sum_three_permuted_u_equals_one e1))
    rw [lt_min_iff] at s2
    have l1 := Real.log_lt_log sum_three_permuted_u_equals_one s1
    have height_2_decomposition := Real.log_lt_log (sum_three_permuted_u_equals_one.trans s1) s2.2
    rw [Real.log_mul sum_three_permuted_u_equals_one.ne' (Real.exp_ne_zero _), Real.log_exp] at height_2_decomposition
    have ad : good_sequence_properties c a σ := ⟨h.1, norm_pos_iff.1 (sum_three_permuted_u_equals_one.trans s1), s2.1, h.2.2.2.trans_le (max_le_max le_rfl s1.le)⟩
    exact ⟨σ, ad, abs_pos.2 (by linarith), h1 σ ad (by simpa using s1) (abs_lt.2 ⟨by linarith, by linarith⟩)⟩

variable (a ρ) in
def subexponential_growth (g : F) (n : ℤ) : Prop := set_indicator_representation c a ρ o fun σ =>
  log_cubed_bound (H.v a σ g) = log_cubed_bound (H.v a ρ g) - n * |Real.log ‖σ‖ - Real.log ‖ρ‖|

theorem matrix_mul_2x2_entry {x y : F} {m n : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : subexponential_growth H a ρ o x m) (h2 : subexponential_growth H a ρ o y n) :
    subexponential_growth H a ρ o (x * y) (m + n) := by
  obtain ⟨ε, e, h3⟩ := h1.ramsey_and h2
  refine ⟨ε, e, fun σ s1 s2 main_theorem_chain_2_main_implication_chains => ?_⟩
  obtain ⟨e1, e2⟩ := h3 σ s1 s2 main_theorem_chain_2_main_implication_chains
  rw [map_mul, map_mul, (components_additive_under_multiplication (valuation_nonzero_on_nonzero _ hx) (valuation_nonzero_on_nonzero _ hy)).1, (components_additive_under_multiplication (valuation_nonzero_on_nonzero _ hx) (valuation_nonzero_on_nonzero _ hy)).1, e1, e2]
  push_cast; ring

theorem valuation_inverse_negates (v : Valuation F Γ) {x : F} (hx : x ≠ 0) : log_cubed_bound (v x⁻¹) = -log_cubed_bound (v x) ∧ valuation_int_part (v x⁻¹) = -valuation_int_part (v x) := by
  have := components_additive_under_multiplication (valuation_nonzero_on_nonzero v hx) (valuation_nonzero_on_nonzero v (inv_ne_zero hx))
  rw [← map_mul, mul_inv_cancel₀ hx, map_one, identity_has_trivial_components.1, identity_has_trivial_components.2] at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem has_valuation_shift_embedding (t : K) : subexponential_growth H a ρ o (ι t) 0 := ⟨1, one_pos, fun σ _ _ _ => by simp [H.norm]⟩

include h in
theorem has_valuation_shift_unit {x : F} (hx : ∀ b σ, good_sequence_properties c b σ → H.v b σ (x - 1) < 1) : subexponential_growth H a ρ o x 0 :=
  ⟨1, one_pos, fun σ s _ _ => by simp [valuation_near_one_implies_unit_valuation _ (hx a σ s), valuation_near_one_implies_unit_valuation _ (hx a ρ h)]⟩

include h in
theorem has_valuation_shift_linear (α : K) : subexponential_growth H a ρ o (z - ι α)
    (if o then (if ‖α - a‖ ≤ ‖ρ‖ then -1 else 0) else if ‖α - a‖ < ‖ρ‖ then 1 else 0) := by
  have sum_three_permuted_u_equals_one : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  refine ⟨if α - a = 0 ∨ ‖α - a‖ = ‖ρ‖ then 1 else |Real.log ‖α - a‖ - Real.log ‖ρ‖|, ?_, fun σ s1 s2 main_theorem_chain_2_main_implication_chains => ?_⟩
  · split_ifs with h'
    · exact one_pos
    · push_neg at h'
      exact abs_pos.2 (sub_ne_zero.2 fun e => h'.2 (Real.log_injOn_pos (norm_pos_iff.2 h'.1) sum_three_permuted_u_equals_one e))
  have s0 : 0 < ‖σ‖ := norm_pos_iff.2 s1.2.1
  beta_reduce
  rw [derivation_valuation_shift_formula H s1, derivation_valuation_shift_formula H h, H.norm, H.norm]
  cases o
  · have s2 : ‖σ‖ < ‖ρ‖ := by simpa using s2
    have l1 := Real.log_lt_log s0 s2
    rw [abs_of_neg (by linarith)] at main_theorem_chain_2_main_implication_chains ⊢
    rcases lt_trichotomy ‖α - a‖ ‖ρ‖ with t | t | t
    · have : ‖α - a‖ ≤ ‖σ‖ := not_lt.1 fun t' => by
        have height_2_decomposition := Real.log_lt_log s0 t'
        have height_2_forces_zero := Real.log_lt_log (s0.trans t') t
        rw [if_neg (not_or.2 ⟨norm_pos_iff.1 (s0.trans t'), t.ne⟩), abs_of_neg (by linarith)] at main_theorem_chain_2_main_implication_chains
        linarith
      simp [this, t, t.le]
    · simp [t, s2.not_ge]
    · simp [t.not_ge, (s2.trans t).not_ge, t.not_gt]
  · have s2 : ‖ρ‖ < ‖σ‖ := by simpa using s2
    have l1 := Real.log_lt_log sum_three_permuted_u_equals_one s2
    rw [abs_of_pos (by linarith)] at main_theorem_chain_2_main_implication_chains ⊢
    by_cases t : ‖α - a‖ ≤ ‖ρ‖
    · simp [t, t.trans s2.le]
    · have t' := not_le.1 t
      have : ¬ ‖α - a‖ ≤ ‖σ‖ := fun t'' => by
        have height_2_decomposition := Real.log_le_log (sum_three_permuted_u_equals_one.trans t') t''
        have height_2_forces_zero := Real.log_lt_log sum_three_permuted_u_equals_one t'
        rw [if_neg (not_or.2 ⟨norm_pos_iff.1 (sum_three_permuted_u_equals_one.trans t'), t'.ne'⟩), abs_of_pos (by linarith)] at main_theorem_chain_2_main_implication_chains
        linarith
      simp [t, this]

include h in
theorem exists_valuation_shift (g : F) (hg : g ≠ 0) : ∃ n, subexponential_growth H a ρ o g n := by
  refine ite_one_zero H h (fun g => ∃ n, subexponential_growth H a ρ o g n) (fun t _ => ⟨_, has_valuation_shift_embedding H o t⟩) (fun α => ⟨_, has_valuation_shift_linear H h o α⟩)
    (fun x hx => ⟨_, has_valuation_shift_unit H h o hx⟩) (fun x y hx hy ⟨_, h1⟩ ⟨_, h2⟩ => ⟨_, matrix_mul_2x2_entry H o hx hy h1 h2⟩) ?_ g hg
  rintro x hx ⟨n, ε, e, h1⟩
  refine ⟨-n, ε, e, fun σ s1 s2 main_theorem_chain_2_main_implication_chains => ?_⟩
  beta_reduce
  rw [(valuation_inverse_negates _ hx).1, (valuation_inverse_negates _ hx).1, h1 σ s1 s2 main_theorem_chain_2_main_implication_chains]
  push_cast; ring

def product_at_index_definition (g : F) : Γ := if hg : g = 0 then 0 else
  ((Multiplicative.ofAdd (toLex (log_cubed_bound (H.v a ρ g), -(exists_valuation_shift H h o g hg).choose)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem valuation_def_properties {g : F} (hg : g ≠ 0) : product_at_index_definition H h o g ≠ 0 ∧ log_cubed_bound (product_at_index_definition H h o g) = log_cubed_bound (H.v a ρ g) ∧
    subexponential_growth H a ρ o g (valuation_int_part (product_at_index_definition H h o g)) ∧ ∀ n, subexponential_growth H a ρ o g n → valuation_int_part (product_at_index_definition H h o g) = n := by
  have s := (exists_valuation_shift H h o g hg).choose_spec
  rw [product_at_index_definition, dif_neg hg, real_component_of_lex_construction, integer_component_of_lex_construction, neg_neg]
  refine ⟨WithZero.coe_ne_zero, rfl, s, fun n hn => ?_⟩
  obtain ⟨σ, -, t, e1, e2⟩ := (s.ramsey_and hn).eventually_near_rho_witness h
  exact_mod_cast mul_right_cancel₀ t.ne' (sub_right_injective (e1.symm.trans e2))

theorem valuation_lt_implies_valuation_lt_valuation_approximation_graph {g k : F} (hlt : product_at_index_definition H h o k < product_at_index_definition H h o g) : set_indicator_representation c a ρ o fun σ =>
    0 < |Real.log ‖σ‖ - Real.log ‖ρ‖| → H.v a σ k < H.v a σ g := by
  have hg : g ≠ 0 := fun e => by simp [e, product_at_index_definition] at hlt
  by_cases hk : k = 0
  · exact ⟨1, one_pos, fun σ _ _ _ _ => by rw [hk, map_zero]; exact zero_lt_iff.2 (valuation_nonzero_on_nonzero _ hg)⟩
  obtain ⟨permuted_u_nonzero, g1, g2, -⟩ := valuation_def_properties H h o hg
  obtain ⟨drop_first_var_aeval, product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm, -⟩ := valuation_def_properties H h o hk
  rw [← not_le, order_characterization_via_components permuted_u_nonzero drop_first_var_aeval, g1, product_le_c_m_sq_both_le_m, not_or, not_lt, not_and, not_le] at hlt
  obtain ⟨ε, e, h3⟩ := g2.ramsey_and product_le_c_m_sq_one_le_cm
  set N : ℝ := (valuation_int_part (product_at_index_definition H h o g) : ℝ) - valuation_int_part (product_at_index_definition H h o k) with hN
  rcases hlt.1.lt_or_eq with t | t
  · refine ⟨min ε ((log_cubed_bound (H.v a ρ g) - log_cubed_bound (H.v a ρ k)) / (|N| + 1)), lt_min e (by
      have := sub_pos.2 t; positivity), fun σ s1 s2 main_theorem_chain_2_main_implication_chains main_theorem_chain_3_main_implication_chains => ?_⟩
    obtain ⟨e1, e2⟩ := h3 σ s1 s2 (main_theorem_chain_2_main_implication_chains.trans_le (min_le_left _ _))
    have hypotheses_implication_chain := (lt_div_iff₀ (by positivity)).1 (main_theorem_chain_2_main_implication_chains.trans_le (min_le_right _ _))
    rw [valuation_order_via H hk hg, e1, e2]
    nlinarith [le_abs_self N]
  · refine ⟨ε, e, fun σ s1 s2 main_theorem_chain_2_main_implication_chains main_theorem_chain_3_main_implication_chains => ?_⟩
    obtain ⟨e1, e2⟩ := h3 σ s1 s2 main_theorem_chain_2_main_implication_chains
    have : (valuation_int_part (product_at_index_definition H h o g) : ℝ) < valuation_int_part (product_at_index_definition H h o k) := by exact_mod_cast hlt.2 t.symm
    rw [valuation_order_via H hk hg, e1, e2, t]
    nlinarith

theorem valuation_le_max_valuation_approximation_graph {x y k : F} (boolean_component_weight : ∀ σ, good_sequence_properties c a σ → H.v a σ k ≤ max (H.v a σ x) (H.v a σ y)) :
    product_at_index_definition H h o k ≤ max (product_at_index_definition H h o x) (product_at_index_definition H h o y) := by
  by_contra hn
  rw [not_le, max_lt_iff] at hn
  obtain ⟨σ, s, t, e1, e2⟩ := ((valuation_lt_implies_valuation_lt_valuation_approximation_graph H h o hn.1).ramsey_and (valuation_lt_implies_valuation_lt_valuation_approximation_graph H h o hn.2)).eventually_near_rho_witness h
  exact absurd (boolean_component_weight σ s) (not_le.2 (max_lt (e1 t) (e2 t)))

def prod_X_over_list : Valuation F Γ where
  toFun := product_at_index_definition H h o
  map_zero' := dif_pos rfl
  map_one' := both_opaque_functions_zero_implies_one (valuation_def_properties H h o one_ne_zero).1 (by rw [(valuation_def_properties H h o one_ne_zero).2.1, map_one, identity_has_trivial_components.1])
    ((valuation_def_properties H h o one_ne_zero).2.2.2 0 (by simpa using has_valuation_shift_embedding (a := a) (ρ := ρ) H o 1))
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx, product_at_index_definition]
    by_cases hy : y = 0
    · simp [hy, product_at_index_definition]
    obtain ⟨x0, x1, C0prime_lower_bound, -⟩ := valuation_def_properties H h o hx
    obtain ⟨residual_vector, parameter_y_at_least_one, y2, -⟩ := valuation_def_properties H h o hy
    obtain ⟨drop_first_var_aeval, product_le_c_m_sq_both_le_m, -, product_le_c_m_sq_one_le_cm⟩ := valuation_def_properties H h o (mul_ne_zero hx hy)
    rw [gamma_decomposition_from_lex_pair _ drop_first_var_aeval, gamma_decomposition_from_lex_pair _ (mul_ne_zero x0 residual_vector), (components_additive_under_multiplication x0 residual_vector).1, (components_additive_under_multiplication x0 residual_vector).2, product_le_c_m_sq_both_le_m,
      product_le_c_m_sq_one_le_cm _ (matrix_mul_2x2_entry H o hx hy C0prime_lower_bound y2), x1, parameter_y_at_least_one, map_mul, (components_additive_under_multiplication (valuation_nonzero_on_nonzero _ hx) (valuation_nonzero_on_nonzero _ hy)).1]
  map_add_le_max' x y := valuation_le_max_valuation_approximation_graph H h o fun σ _ => Valuation.map_add _ _ _

theorem valuation_satisfies_property_valuation_approximation_graph : approximation_sequence p (prod_X_over_list H h o) (H.δ a) := by
  refine ⟨fun x y => ?_, fun x y => ?_, ?_⟩
  · rw [mul_max, ← map_mul, ← map_mul]
    exact valuation_le_max_valuation_approximation_graph H h o fun σ s => by rw [map_mul, map_mul, ← mul_max]; exact (H.ap a σ s).add x y
  · rw [← map_mul, ← map_mul, ← max_self (prod_X_over_list H h o (_ * _))]
    exact valuation_le_max_valuation_approximation_graph H h o fun σ s => by rw [max_self, map_mul, map_mul]; exact (H.ap a σ s).mul x y
  · rw [← map_mul, ← max_self (prod_X_over_list H h o (_ * _))]
    exact valuation_le_max_valuation_approximation_graph H h o fun σ s => by rw [max_self, map_mul]; exact (H.ap a σ s).prime
end Germ

end valuation_approximation_graph

end bounded_height_framework.valuation_derivation_framework
