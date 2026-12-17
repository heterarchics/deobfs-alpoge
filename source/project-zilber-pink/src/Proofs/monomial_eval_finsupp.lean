import Proofs.analytic_dependence_transfer

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.C
open Matrix Complex matrix_quadratic_form_bounds Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}
open Finsupp (degree mapDomain)

section
variable {κ : Type} (x : κ → ℂ)
def monomial_to_poly (β : κ →₀ ℕ) : ℂ := β.prod fun k e => x k ^ e
@[simp] theorem monomial_eval_zero_symmetric_algebra_coefficients : monomial_to_poly x 0 = 1 := rfl
@[simp] theorem S_multiplicative (β β' : κ →₀ ℕ) : monomial_to_poly x (β + β') = monomial_to_poly x β * monomial_to_poly x β' :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
@[simp] theorem monomial_eval_single (k : κ) (e : ℕ) : monomial_to_poly x (Finsupp.single k e) = x k ^ e := Finsupp.prod_single_index (pow_zero _)
theorem monomial_eval_nsmul (n : ℕ) (β : κ →₀ ℕ) : monomial_to_poly x (n • β) = monomial_to_poly x β ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, S_multiplicative, ih, pow_succ]
theorem monomial_eval_finset_sum {ι : Type} (s : Finset ι) (f : ι → κ →₀ ℕ) : monomial_to_poly x (∑ i ∈ s, f i) = ∏ i ∈ s, monomial_to_poly x (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => rw [Finset.sum_cons, Finset.prod_cons, S_multiplicative, ih]
theorem monomial_eval_mul_symmetric_algebra_coefficients (y : κ → ℂ) (β : κ →₀ ℕ) : monomial_to_poly (fun k => x k * y k) β = monomial_to_poly x β * monomial_to_poly y β := by
  simp only [monomial_to_poly, mul_pow, Finsupp.prod_mul]
theorem monomial_eval_smul (s : ℂ) (β : κ →₀ ℕ) : monomial_to_poly (s • x) β = s ^ degree β * monomial_to_poly x β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b h h' => rw [S_multiplicative, S_multiplicative, h, h', map_add, pow_add]; ring
  | single k e => simp [mul_pow]
theorem monomial_eval_map_domain {κ' : Type} (f : κ' → κ) (β : κ' →₀ ℕ) : monomial_to_poly x (mapDomain f β) = monomial_to_poly (fun k => x (f k)) β :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
theorem eval_monomial_symmetric_algebra_coefficients (β : κ →₀ ℕ) (a : ℂ) : eval x (monomial β a) = a * monomial_to_poly x β := eval_monomial
variable {x}
theorem monomial_eval_ne_zero_iff {β : κ →₀ ℕ} : monomial_to_poly x β ≠ 0 ↔ ∀ k ∈ β.support, x k ≠ 0 :=
  Finset.prod_ne_zero_iff.trans (forall₂_congr fun _ h => pow_ne_zero_iff (Finsupp.mem_support_iff.1 h))
theorem weighted_degree_preservation {ι : Type} {α : ι → κ →₀ ℕ} {N : ℕ} (h : ∀ i, degree (α i) = N) {y : κ → ℂ} (p : valid_params_probabilistic_independence_bounds x y) :
    valid_params_probabilistic_independence_bounds (monomial_two_var α x) (monomial_two_var α y) := by
  obtain ⟨s, s0, rfl⟩ := p
  exact ⟨s ^ N, pow_ne_zero _ s0, funext fun i => h i ▸ monomial_eval_smul x s (α i)⟩
end

theorem rational_independence_exponentiation {O : Type} [Fintype O] (G : Set (O → ℚ)) (y : O → ℂ) (y0_in_domain_X : ∀ o, y o ≠ 0)
    (h : ∀ p q : O → ℕ, (∀ v ∈ G, ∑ o, (p o : ℚ) * v o = ∑ o, (q o : ℚ) * v o) → ∏ o, y o ^ p o = ∏ o, y o ^ q o) :
    ∃ w ∈ Submodule.span ℂ ((fun (v : O → ℚ) o => (v o : ℂ)) '' G), ∀ o, y o = ex (w o) := by
  choose w hw using fun o => (⟨_, ex_log_div_2pi_i_eq_self (y0_in_domain_X o)⟩ : ∃ w, ex w = y o)
  have e : ∀ (R : Type) [CommRing R] (a : O → ℤ) (v : O → R), ∑ o, (a o : R) * v o =
      ∑ o, ((a o).toNat : R) * v o - ∑ o, ((-a o).toNat : R) * v o := fun R _ a v => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun o _ => by
      rw [← sub_mul, ← Int.cast_natCast, ← Int.cast_natCast (-a o).toNat, ← Int.cast_sub, Int.toNat_sub_toNat_neg]
  obtain ⟨n, hn⟩ := dual_rep G w fun a ha => by
    rw [e]
    refine ex_eq_ad_exp ?_
    simp only [ex_sum_to_prod, ex_nat_mul_pow, hw]
    exact h _ _ fun v boolean_component_weight => sub_eq_zero.1 ((e ℚ a v).symm.trans (ha v boolean_component_weight))
  exact ⟨_, hn, fun o => by rw [sub_eq_add_neg, exp_addition_formula, ← Int.cast_neg, exp_int_one, mul_one, hw]⟩

def extract_witness_from_existential_bounded_field_degree_framework : (coefficient_sum_type g r M →₀ ℕ) →+ (optional_ordered_pair r → ℕ) := Finsupp.liftAddHom fun k => AddMonoidHom.single (fun _ => ℕ) k.1
@[simp] theorem finsupp_to_pi_single (k : coefficient_sum_type g r M) (e : ℕ) : extract_witness_from_existential_bounded_field_degree_framework (Finsupp.single k e) = Pi.single k.1 e :=
  Finsupp.liftAddHom_apply_single _ _ _
def p_is_unit (c : optional_ordered_pair r → separating_model_data g M) : (optional_ordered_pair r → ℕ) →+ (coefficient_sum_type g r M →₀ ℕ) :=
  ⟨⟨fun d => ∑ o, Finsupp.single (o, c o) (d o), by simp⟩, fun a b => by
    simp only [Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib]⟩
theorem pi_to_finsupp_apply (c : optional_ordered_pair r → separating_model_data g M) (d : optional_ordered_pair r → ℕ) : p_is_unit c d = ∑ o, Finsupp.single (o, c o) (d o) := rfl
@[simp] theorem pi_to_finsupp_single (c : optional_ordered_pair r → separating_model_data g M) (o : optional_ordered_pair r) (e : ℕ) : p_is_unit c (Pi.single o e) = Finsupp.single (o, c o) e := by
  rw [pi_to_finsupp_apply, Finset.sum_eq_single o (fun b _ h => by simp [h]) (by simp), Pi.single_eq_same]
@[simp] theorem finsupp_pi_inverse (c : optional_ordered_pair r → separating_model_data g M) (d : optional_ordered_pair r → ℕ) : extract_witness_from_existential_bounded_field_degree_framework (p_is_unit c d) = d := by
  simp only [pi_to_finsupp_apply, map_sum, finsupp_to_pi_single, Finset.univ_sum_single]
theorem multiset_prod_eval_eq_prod_pow (x : coefficient_sum_type g r M → ℂ) (c : optional_ordered_pair r → separating_model_data g M) (d : optional_ordered_pair r → ℕ) : monomial_to_poly x (p_is_unit c d) = ∏ o, x (o, c o) ^ d o := by
  simp only [pi_to_finsupp_apply, monomial_eval_finset_sum, monomial_eval_single]
def wt {R : Type} [CommRing R] (v : optional_ordered_pair r → R) : (coefficient_sum_type g r M →₀ ℕ) →+ R :=
  ⟨⟨fun β => ∑ o, (extract_witness_from_existential_bounded_field_degree_framework β o : R) * v o, by simp⟩, fun a b => by
    simp only [map_add, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]⟩
theorem wt_apply {R : Type} [CommRing R] (v : optional_ordered_pair r → R) (β : coefficient_sum_type g r M →₀ ℕ) : wt v β = ∑ o, (extract_witness_from_existential_bounded_field_degree_framework β o : R) * v o := rfl
@[simp] theorem wt_single {R : Type} [CommRing R] (v : optional_ordered_pair r → R) (k : coefficient_sum_type g r M) (e : ℕ) :
    wt v (Finsupp.single k e) = e * v k.1 := by
  rw [wt_apply, finsupp_to_pi_single, Finset.sum_eq_single k.1 (fun b _ h => by simp [h]) (by simp), Pi.single_eq_same]
theorem wt_eq_sum_mul (v : optional_ordered_pair r → ℚ) (β : coefficient_sum_type g r M →₀ ℕ) : (β.sum fun k e => (e : ℚ) * v k.1) = wt v β := by
  conv_rhs => rw [← β.sum_single, map_finsuppSum]
  simp only [wt_single]
theorem wt_one_eq_degree (β : coefficient_sum_type g r M →₀ ℕ) : wt (1 : optional_ordered_pair r → ℚ) β = degree β := by
  rw [← wt_eq_sum_mul]; simp [Finsupp.sum, Finsupp.degree_apply]
theorem exp_wt_commutes (w : optional_ordered_pair r → ℂ) (β : coefficient_sum_type g r M →₀ ℕ) : monomial_to_poly (fun k => ex (w k.1)) β = ex (wt w β) := by
  induction β using Finsupp.induction_linear with
  | zero => simp [complex_exponential_at_zero_equals_one]
  | add a b h h' => rw [S_multiplicative, h, h', map_add, exp_addition_formula]
  | single k e => simp [ex_nat_mul_pow]
def int_to_rat_coe (S : neighborhood_structure r ℚ) (o : optional_ordered_pair r) : ℚ := fin_enum_to_poly_ring o ⬝ᵥ S *ᵥ fin_enum_to_poly_ring o
def exists_renaming_subgroup (𝔲 : Sub r) : Set (optional_ordered_pair r → ℚ) := insert 1 (int_to_rat_coe '' 𝔲)
theorem equiv_iff_separating_set {𝔲 : Sub r} {β β' : coefficient_sum_type g r M →₀ ℕ} : equivalent_quadratic_forms 𝔲 β β' ↔ ∀ v ∈ exists_renaming_subgroup 𝔲, wt v β = wt v β' := by
  rw [exists_renaming_subgroup, Set.forall_mem_insert, Set.forall_mem_image, wt_one_eq_degree, wt_one_eq_degree, Nat.cast_inj]
  exact and_congr_right' (forall₂_congr fun S _ => by rw [← wt_eq_sum_mul, ← wt_eq_sum_mul]; rfl)
theorem same_support_implies_equiv {𝔲 : Sub r} {β β' : coefficient_sum_type g r M →₀ ℕ} (h : extract_witness_from_existential_bounded_field_degree_framework β = extract_witness_from_existential_bounded_field_degree_framework β') : equivalent_quadratic_forms 𝔲 β β' :=
  equiv_iff_separating_set.2 fun v _ => by rw [wt_apply, wt_apply, h]
theorem prod_pow_units_add (S S' : triplet_structure r) (o : optional_ordered_pair r) : prod_pow_units (S + S') o = prod_pow_units S o + prod_pow_units S' o := by
  rw [prod_pow_units, prod_pow_units, prod_pow_units, add_mulVec, dotProduct_add, add_div]
theorem smul_symmetric_algebra_coefficients (a : ℂ) (S : triplet_structure r) (o : optional_ordered_pair r) : prod_pow_units (a • S) o = a * prod_pow_units S o := by
  rw [prod_pow_units, prod_pow_units, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_div_assoc]
theorem map_rat_cast (S : neighborhood_structure r ℚ) (o : optional_ordered_pair r) : prod_pow_units (S.map Rat.cast) o = int_to_rat_coe S o / 2 := by
  simp [prod_pow_units, int_to_rat_coe, dotProduct, mulVec]
theorem none_zero (S : triplet_structure r) : prod_pow_units S none = 0 := by simp [prod_pow_units, fin_enum_to_poly_ring, dotProduct]
theorem diag_symmetric_algebra_coefficients (S : triplet_structure r) (i : Fin r) (h) : prod_pow_units S (some ⟨(i, i), h⟩) = S i i / 2 := by
  simp [prod_pow_units, fin_enum_to_poly_ring, dotProduct, mulVec, apply_ite (Rat.cast : ℚ → ℂ)]
theorem symmetric_pair_formula (S : triplet_structure r) {i j : Fin r} (n : i ≠ j) (h) :
    prod_pow_units S (some ⟨(i, j), h⟩) = (S i i + S i j + S j i + S j j) / 2 := by
  rw [prod_pow_units, show (fun k => (fin_enum_to_poly_ring (some ⟨(i, j), h⟩) k : ℂ)) = Pi.single i 1 + Pi.single j 1 from funext fun k => by
    by_cases a : k = i
    · simp [fin_enum_to_poly_ring, a, n]
    · by_cases b : k = j <;> simp [fin_enum_to_poly_ring, a, b, n.symm]]
  simp [mulVec_add]
  ring
theorem symmetric_decomposition_of_function (w : optional_ordered_pair r → ℂ) : ∃ S : triplet_structure r, S.IsSymm ∧ ∀ o, w o = w none + prod_pow_units S o := by
  let u : Fin r → Fin r → ℂ := fun i j => w (some ⟨(min i j, max i j), min_le_max⟩) - w none
  have witt_trunc_lift : ∀ i j, u j i = u i j := fun i j => by simp only [u, min_comm j, max_comm j]
  refine ⟨Matrix.of fun i j => if i = j then 2 * u i i else u i j - u i i - u j j, ?_, ?_⟩
  · ext i j
    by_cases h : i = j
    · simp [h]
    · simp only [transpose_apply, of_apply, h, Ne.symm h, if_false, witt_trunc_lift i j]; ring
  · rintro (_ | ⟨⟨i, j⟩, h⟩)
    · rw [none_zero, add_zero]
    have : u i j = w (some ⟨(i, j), h⟩) - w none := by
      have h' : i ≤ j := h
      simp only [u, min_eq_left h', max_eq_right h']
    by_cases n : i = j
    · subst n; rw [diag_symmetric_algebra_coefficients, of_apply, if_pos rfl, this]; ring
    · rw [symmetric_pair_formula _ n]
      simp only [of_apply, n, Ne.symm n, if_false, if_true, witt_trunc_lift i j, this]; ring
theorem symmetric_rational_matrix_vanishes {S : neighborhood_structure r ℚ} (h : S.IsSymm) (e : int_to_rat_coe S = 0) : S = 0 := by
  have z : ∀ o, prod_pow_units (S.map Rat.cast) o = 0 := fun o => by simp [map_rat_cast, e]
  have d : ∀ i, S i i = 0 := fun i => by simpa [diag_symmetric_algebra_coefficients] using z (some ⟨(i, i), le_rfl⟩)
  have o : ∀ i j, i < j → S i j = 0 := fun i j a => by
    simpa [symmetric_pair_formula _ a.ne, d, h.apply i j] using z (some ⟨(i, j), a.le⟩)
  ext i j
  rcases lt_trichotomy i j with a | rfl | a
  exacts [o i j a, d i, (h.apply j i).trans (o j i a)]
def linear_map_from_multiset (β : coefficient_sum_type g r M →₀ ℕ) : triplet_structure r →ₗ[ℂ] ℂ where
  toFun S := wt (prod_pow_units S) β
  map_add' S S' := by simp only [wt_apply, prod_pow_units_add, mul_add, Finset.sum_add_distrib]
  map_smul' a S := by simp only [wt_apply, smul_symmetric_algebra_coefficients, Finset.mul_sum, mul_left_comm, smul_eq_mul, RingHom.id_apply]
theorem linear_map_rational_cast_identity (β : coefficient_sum_type g r M →₀ ℕ) (S : neighborhood_structure r ℚ) : linear_map_from_multiset β (S.map Rat.cast) = (wt (int_to_rat_coe S) β / 2 : ℚ) := by
  change wt _ _ = _
  simp only [wt_apply, map_rat_cast, Finset.sum_div, mul_div_assoc]
  push_cast; rfl
theorem linear_map_invariant_under_equivalence {𝔲 : Sub r} {β β' : coefficient_sum_type g r M →₀ ℕ} (h : equivalent_quadratic_forms 𝔲 β β') {S : triplet_structure r} (m : S ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ 𝔲) : linear_map_from_multiset β S = linear_map_from_multiset β' S :=
  LinearMap.eqOn_span (by rintro _ ⟨A, a, rfl⟩; rw [linear_map_rational_cast_identity, linear_map_rational_cast_identity, equiv_iff_separating_set.1 h _ (.inr ⟨A, a, rfl⟩)]) m
theorem span_decomposition_characterization {𝔲 : Sub r} {w : optional_ordered_pair r → ℂ} (h : w ∈ Submodule.span ℂ ((fun (v : optional_ordered_pair r → ℚ) o => (v o : ℂ)) '' exists_renaming_subgroup 𝔲)) :
    ∃ a, ∃ S ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ 𝔲, ∀ o, w o = a + prod_pow_units S o := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_, rfl | ⟨A, a, rfl⟩, rfl⟩ := hx
    · exact ⟨1, 0, zero_mem _, fun o => by simp [prod_pow_units]⟩
    · exact ⟨0, (2 : ℂ) • A.map Rat.cast, Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, a, rfl⟩), fun o => by
        rw [smul_symmetric_algebra_coefficients, map_rat_cast]; ring⟩
  | zero => exact ⟨0, 0, zero_mem _, fun o => by simp [prod_pow_units]⟩
  | add x y _ _ a b =>
    obtain ⟨a, S, m, e⟩ := a
    obtain ⟨a', S', m', e'⟩ := b
    exact ⟨a + a', _, add_mem m m', fun o => by rw [Pi.add_apply, e, e', prod_pow_units_add]; ring⟩
  | smul t x _ a =>
    obtain ⟨a, S, m, e⟩ := a
    exact ⟨t * a, _, Submodule.smul_mem _ t m, fun o => by rw [Pi.smul_apply, e, smul_symmetric_algebra_coefficients, smul_eq_mul]; ring⟩
theorem weight_function_shift_multiplicative (l : symplectic_orbit_axioms_bundle) (bound_iterated : germ_valuation_axioms) {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) {S : triplet_structure r} (hS : S.IsSymm)
    (β : coefficient_sum_type g r M →₀ ℕ) : monomial_to_poly (co M (T + corner_pair g S)) β = ex (linear_map_from_multiset β S) * monomial_to_poly (co M T) β := by
  rw [funext ((shift_by_symmetric_scales_coefficient l bound_iterated h hS).2 M), monomial_eval_mul_symmetric_algebra_coefficients, exp_wt_commutes (prod_pow_units S)]; rfl
theorem orbit_under_symmetric_subspace (l : symplectic_orbit_axioms_bundle) {𝔲 : Sub r} (h : ∀ S ∈ 𝔲, S.IsSymm) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) :
    shifted_set (pair_well_formed g 𝔲) T = {T' | ∃ S ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ 𝔲, T' = T + corner_pair g S} := (((l.orbit_stabilizer_axioms_2 g r).2.2 T hT).2.2.2.2.2 𝔲 h).2.2.2
theorem pair_representation_set {𝔲 : Sub r} {x : coefficient_sum_type g r M → ℂ} {n : ℕ} {α : Fin n → coefficient_sum_type g r M →₀ ℕ}
    (h : ∀ s : Finset (coefficient_sum_type g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, equivalent_quadratic_forms 𝔲 β β') → ∃ (γ : coefficient_sum_type g r M →₀ ℕ) (e : ℕ),
      (∀ k ∈ γ.support, x k ≠ 0) ∧ ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ i, α (j i)) {β β' : coefficient_sum_type g r M →₀ ℕ}
    (k : equivalent_quadratic_forms 𝔲 β β') : ∃ (γ : coefficient_sum_type g r M →₀ ℕ) (e : ℕ) (j j' : Fin e → Fin n), monomial_to_poly x γ ≠ 0 ∧ ∀ y,
      monomial_to_poly y β * monomial_to_poly y γ = ∏ i, monomial_two_var α y (j i) ∧ monomial_to_poly y β' * monomial_to_poly y γ = ∏ i, monomial_two_var α y (j' i) := by
  classical
  obtain ⟨γ, e, a, b⟩ := h {β, β'} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [same_support_implies_equiv rfl, k, equiv_iff_separating_set.2 fun v h => (equiv_iff_separating_set.1 k v h).symm, same_support_implies_equiv rfl])
  obtain ⟨j, hj⟩ := b β (by simp)
  obtain ⟨j', hj'⟩ := b β' (by simp)
  exact ⟨γ, e, j, j', monomial_eval_ne_zero_iff.2 a, fun y => ⟨by rw [← S_multiplicative, hj, monomial_eval_finset_sum]; rfl, by rw [← S_multiplicative, hj', monomial_eval_finset_sum]; rfl⟩⟩

end theta_series_lie_algebra.C
