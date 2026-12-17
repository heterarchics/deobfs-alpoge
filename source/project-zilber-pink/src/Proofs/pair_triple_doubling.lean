import Proofs.galois_cocycle_matrices

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open Matrix
open frobenius_lift_framework (graded_structure)
variable {n l p N M : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : sq_matrix n A} {Z : vec_2 n A} {φ : A →+* A}

theorem gamma_component_divisibility {I J : Ideal A} (h : ∀ a ∈ I, (p : A) * φ a ∈ J) (P : sq_matrix n A) {v v' : vec_2 n A} (e : ∀ i, v i - v' i ∈ I) :
    Ideal.Quotient.mk J ∘ ((p : A) • φ ∘ (P *ᵥ v)) = Ideal.Quotient.mk J ∘ ((p : A) • φ ∘ (P *ᵥ v')) := funext fun i =>
  Ideal.Quotient.eq.2 (by
    have := h _ (sum_mem fun j (_ : j ∈ Finset.univ) => I.mul_mem_left (P i j) (e j))
    simp only [mul_sub, Finset.sum_sub_distrib, map_sub] at this
    exact this)

namespace hypothesis_structure_nonzero_weights
variable (E : hypothesis_structure_nonzero_weights H μ A)
include E
theorem pair_implies_triple_at_one (a : index_type_third_coproduct p H μ Λ G) : p_adic_field_data p H Λ 1 G := by
  obtain ⟨g, a, rfl⟩ := a
  exact additive_weight_support_and_adic_conditions (N := 1) ⟨fun x => (pow_one (p : A)).symm ▸ E.scalar_mul_ad_commute x, ⟨_, E.product_mu_neg_mu⟩, diagonal_matrix_weight_support (H := H) (S := Λ) Λ.zero_mem _⟩ (zero_case_weight_support_and_adic_conditions a)
theorem pair_implies_triple_at_n (a : index_type_third_coproduct p H μ Λ G) (N : ℕ) : p_adic_field_data p H Λ N (iterate_map_multiply φ G N) := by
  induction N with
  | zero => exact zero_case_weight_support_and_adic_conditions one_weight_support_and_adic_conditions
  | succ N ih => exact additive_weight_support_and_adic_conditions (matrix_condition_map_ring_hom ih φ) (E.pair_implies_triple_at_one a)
theorem pair_doubling_exponent (a : Pair p H μ Λ φ N G G' Γ) : Pair p H μ Λ φ (2 * N) G (G'.map (φ ^ N : A →+* A)) (exponent_q_P φ G Γ N) :=
  ⟨⟨a.wn.1, map_preservation_p_adic_approximation_main_3 a.wn.2 _⟩, two_mul N ▸ additive_weight_support_and_adic_conditions (matrix_condition_map_ring_hom a.up _) (E.pair_implies_triple_at_n a.wn.1 N),
    sandwich_mul_distrib (G' := G.map (φ ^ N : A →+* A)) (phi_galois_succ_decomposition N).symm (phi_galois_ring_map_compat a.mapped_G_satisfies_condition _ ((pow_succ' φ N).symm.trans (pow_succ φ N)))⟩
theorem triple_vec_difference_divisibility (r : IsRegular (p : A)) (a : p_adic_field_data p H Λ N Γ) (b : strict_weight_vanishing H (-μ) Γ) : main_arithmetic_geometry_results H μ Λ (Γ *ᵥ E.h - (p : A) ^ N • E.h) := by
  have s : vector_weight_support H Λ E.h := fun i h => by rw [show H.wt i = 0 from E.h_satisfies_weight_zero i h]; exact Λ.zero_mem
  have := E.e2_matrix_product (S := {s | s ⬝ᵥ μ < 0}) ((iff_nonneg.1 b).of_stab _ (regular_det_of_regular_p r a) (k := ad H.L A (Γ *ᵥ E.h - (p : A) ^ N • E.h))
    (fun i j z => by
      rw [L.ad_subtractive_simultaneous_diagonalization_lie, L.ad_smul_linear_bilinear_symplectic_bounds, sub_mul, ← a.1, E.ad_h_maps_to_mu, smul_mul_assoc, ← smul_sub, weight_diagonal_matrix, Matrix.smul_apply, Matrix.sub_apply,
        mul_diagonal, diagonal_mul] at z
      have h1 : H.wt i ⬝ᵥ μ ≠ H.wt j ⬝ᵥ μ := fun e => z (by rw [e, mul_comm, sub_self, smul_zero])
      have h2 := mt (b i j) fun e => z (by simp [e])
      simp only [Set.mem_setOf, sub_dotProduct, dotProduct_neg] at h2 ⊢
      omega) fun s a t (b : 0 ≤ t ⬝ᵥ (-μ)) => by
      simp only [Set.mem_setOf, add_dotProduct, dotProduct_neg] at a b ⊢
      omega)
  refine fun i z => ⟨?_, (sub_eq_add_neg (Γ *ᵥ E.h) _ ▸ (multiplicative_submultiplicative.map_submodule_by_linear (H := H) (S := Λ) a.2.2 s fun _ s _ t => Λ.add_mem s t).add
    (s.smul _).neg_2 :) i z⟩
  have : H.wt i ⬝ᵥ μ < 0 := this i z
  have := abs_le.1 (E.w i)
  omega
theorem triple_mul_closure (a : weight_condition_and_lattice_diff H Λ g) (b : strict_weight_vanishing H (-μ) g) (z : main_arithmetic_geometry_results H μ Λ Z) : main_arithmetic_geometry_results H μ Λ (g *ᵥ Z) := fun i e => by
  have : H.wt i ⬝ᵥ μ ≤ -1 := (iff_nonneg.1 b).map_submodule_by_linear (T := {s | s ⬝ᵥ μ = -1}) (U := {s | s ⬝ᵥ μ ≤ -1}) (fun i e => (z i e).1)
    (fun s (a : 0 ≤ s ⬝ᵥ (-μ)) t b => by
      simp only [Set.mem_setOf, add_dotProduct, dotProduct_neg] at a b ⊢
      omega) i e
  have := abs_le.1 (E.w i)
  exact ⟨by omega, multiplicative_submultiplicative.map_submodule_by_linear (H := H) (S := Λ) (T := Λ) (U := Λ) a.2 (fun i e => (z i e).2) (fun _ s _ t => Λ.add_mem s t) i e⟩
theorem approximate_function (r : IsRegular (p : A)) (a : weight_condition_and_lattice_diff H Λ g) (b : strict_weight_vanishing H (-μ) g) : ∃ Y, main_arithmetic_geometry_results H μ Λ Y ∧ ∀ (c : A) Z, main_arithmetic_geometry_results H μ Λ Z →
    (weight_condition_commute_frobenius p H μ A * g) *ᵥ (c • E.h + Z) = (c * p) • E.h + (p : A) ^ 2 • (c • Y + g *ᵥ Z) := by
  have y := E.triple_vec_difference_divisibility r (zero_case_weight_support_and_adic_conditions a) b
  have d : ∀ (s : ℤ) (x : vec_2 n A), vector_weight_support H {v | v ⬝ᵥ μ = s} x → weight_condition_commute_frobenius p H μ A *ᵥ x = (p : A) ^ (1 - s).toNat • x := fun s x h =>
    funext fun i => by
      by_cases z : x i = 0
      · simp [weight_condition_commute_frobenius, mulVec_diagonal, z]
      · rw [weight_condition_commute_frobenius, mulVec_diagonal, show H.wt i ⬝ᵥ μ = s from h i z]; rfl
  rw [pow_zero, one_smul] at y
  refine ⟨_, y, fun c Z z => ?_⟩
  have e1 : weight_condition_commute_frobenius p H μ A *ᵥ E.h = (p : A) ^ 1 • E.h := d 0 _ fun i e => (congrArg (· ⬝ᵥ μ) (E.h_satisfies_weight_zero i e)).trans (zero_dotProduct μ)
  have e2 : weight_condition_commute_frobenius p H μ A *ᵥ _ = (p : A) ^ 2 • _ := d (-1) _ fun i e => (y i e).1
  have g_inverse_lipschitz : weight_condition_commute_frobenius p H μ A *ᵥ _ = (p : A) ^ 2 • _ := d (-1) _ fun i e => (E.triple_mul_closure a b z i e).1
  rw [mulVec_sub, e1] at e2
  rw [← mulVec_mulVec, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, g_inverse_lipschitz, eq_add_of_sub_eq e2]
  module
theorem lift_is_valuation (P : p_adic_complete_regular p A) (φ : A →+* A) (a : index_type_third_coproduct p H μ Λ G) (u : IsUnit (restricted_submatrix_determinant H μ G)) : ∃ k g, weight_condition_and_lattice_diff H Λ k ∧ strict_weight_vanishing H μ k ∧
    weight_condition_and_lattice_diff H Λ g ∧ strict_weight_vanishing H (-μ) g ∧ commutes_with_all_tovs φ G (weight_condition_commute_frobenius p H μ A * g) k := by
  classical
  obtain ⟨g, a, rfl⟩ := a
  have := P.2
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ : ∃ Q : sq_matrix n A, (∀ v, main_arithmetic_geometry_results H (-μ) Λ (Q *ᵥ v)) ∧ ∀ v, main_arithmetic_geometry_results H (-μ) Λ v → Q *ᵥ v = v :=
    ⟨diagonal fun i => if H.wt i ⬝ᵥ (-μ) = -1 ∧ H.wt i ∈ Λ then 1 else 0, fun v i e => by_contra fun c => e (by
      rw [mulVec_diagonal, ite_eq_right c, zero_mul]), fun v h => funext fun i => by
      by_cases z : v i = 0
      · rw [mulVec_diagonal, z, mul_zero]
      · rw [mulVec_diagonal, ite_eq_left (h i z), one_mul]⟩
  have lo : ∀ v, main_arithmetic_geometry_results H (-μ) Λ (φ ∘ (Q *ᵥ v)) := fun v => vector_weight_support.map (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (q_bracket_bound v) φ
  have property_N : ∀ v, weight_condition_and_lattice_diff H Λ (ex H ((p : A) • φ ∘ (Q *ᵥ v)) * g) := fun v =>
    bounded_mul_F (E.neg_2.ex_mul_vec_eq_id (vector_weight_support.smul (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (lo v) _)) a
  have un : ∀ v, IsUnit (prod_X_sub_C H (-μ) (ex H ((p : A) • φ ∘ (Q *ᵥ v)) * g)) := fun v =>
    E.neg_2.unit_mod_jacobson_lifts (IsAdicComplete.le_jacobson_bot (Ideal.span {(p : A)})) (by
      rw [Matrix.map_mul, E.ex_base_change, show Ideal.Quotient.mk _ ∘ ((p : A) • φ ∘ (Q *ᵥ v)) = 0 from funext fun i =>
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)), complex_exponential_at_zero_equals_one, one_mul, ← prod_X_sub_C_map]
      exact ((isUnit_iff_isUnit_det _).2 (det_product_identity_weight_support_and_adic_conditions (g := g) ▸ u)).map (RingHom.mapMatrix _))
  choose T hT using fun v => (E.neg_2.tower_one_lower_bound (property_N v) (un v)).exists
  obtain ⟨v, e, -⟩ := span_implies (Ideal.span {(p : A)}) (fun v => -T v) fun k v v' h i => by
    have m := fun v => And.intro (vector_weight_support.map (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (hT v).1 (Ideal.Quotient.mk (Ideal.span {(p : A)} ^ (k + 1))))
      (quotient_ker_map_first (hT v).2 (Ideal.Quotient.mk (Ideal.span {(p : A)} ^ (k + 1))))
    have b := (E.neg_2.map (Ideal.Quotient.mk (Ideal.span {(p : A)} ^ (k + 1)))).tower_one_lower_bound (map_weight_support_and_adic_conditions_3 (property_N v') _)
      (unit_preserved_under_map (un v') (Ideal.Quotient.mk _))
    simp only [Matrix.map_mul, E.ex_base_change] at m b
    have m1 := m v
    rw [gamma_component_divisibility (fun a h => by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h ⊢
      rw [pow_succ']
      exact mul_dvd_mul_left _ (by simpa using map_dvd φ h)) Q h] at m1
    exact neg_sub_neg (T v i) (T v' i) ▸ Ideal.Quotient.eq.1 (congrFun (b.unique (m v') m1) i)
  have z : main_arithmetic_geometry_results H (-μ) Λ v := e ▸ vector_weight_support.neg_2 (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (hT v).1
  have t := hT v
  have property_N := property_N v
  have lo := lo v
  rw [neg_eq_iff_eq_neg.1 e] at t
  rw [pm_identity v z] at t property_N lo
  have s : multiplicative_submultiplicative H (to_nat_primrec μ) (ad H.L A v) := vector_weight_support.ad fun i e => show 0 ≤ _ ⬝ᵥ μ by
    have := (z i e).1
    rw [dotProduct_neg] at this; omega
  refine ⟨ex H v, _, E.neg_2.ex_mul_vec_eq_id z, iff_nonneg.2 (((diagonal_matrix_weight_support (to_nat_primrec μ).zero_mem _).add s).add (multiplicative_submultiplicative.smul (sq (ad H.L A v) ▸
    s.mul s fun _ s _ t => (to_nat_primrec μ).add_mem s t) _)), bounded_mul_F property_N (E.neg_2.ex_mul_vec_eq_id t.1), t.2, ?_⟩
  rw [commutes_with_all_tovs, mul_assoc, mul_assoc, E.neg_2.ex_negation_inverse z, mul_one, E.ex_base_change, ← mul_assoc, ← mul_assoc, E.ex_mul_left lo]
theorem indicator_energy_bound (P : p_adic_complete_regular p A) (a : weight_condition_and_lattice_diff H Λ g') (b : strict_weight_vanishing H (-μ) g) (b' : strict_weight_vanishing H (-μ) g')
    (c : commutes_with_all_tovs φ (weight_condition_commute_frobenius p H μ A * g) (weight_condition_commute_frobenius p H μ A * g') Γ) (u : IsUnit g.det) : strict_weight_vanishing H (-μ) Γ := by
  have := P.2
  have e : weight_condition_commute_frobenius p H μ A * (g' * Γ * g⁻¹) = Γ.map φ * weight_condition_commute_frobenius p H μ A := by
    rw [← mul_assoc, ← mul_assoc, c, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
  have k : ∀ k i j, H.wt i ⬝ᵥ (-μ) < H.wt j ⬝ᵥ (-μ) → (p : A) ^ k ∣ Γ i j := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have : strict_weight_vanishing H (-μ) ((g' * Γ * g⁻¹).map (Ideal.Quotient.mk (Ideal.span {(p : A) ^ (k + 1)}))) := fun i j h => by
        have e := congrFun₂ e i j
        have := abs_le.1 (E.w i); have := abs_le.1 (E.w j)
        obtain ⟨w, hw⟩ := ih i j h
        rw [dotProduct_neg, dotProduct_neg] at h
        obtain ⟨d, hd⟩ : ∃ d, (1 - H.wt j ⬝ᵥ μ).toNat = (1 - H.wt i ⬝ᵥ μ).toNat + (d + 1) :=
          ⟨(H.wt i ⬝ᵥ μ - H.wt j ⬝ᵥ μ - 1).toNat, by omega⟩
        rw [weight_condition_commute_frobenius, diagonal_mul, mul_diagonal, hd, pow_add, mul_left_comm, map_apply, hw, map_mul, map_pow, map_natCast] at e
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨φ w * p ^ d, ((P.1.pow _).left e).trans (by ring)⟩)
      have := relation_mul_limit_integral_valuation (relation_mul_limit_integral_valuation (quotient_ker_map_first (product_inverse_in_S b' (bounded_det_F a)) (Ideal.Quotient.mk _)) this) (quotient_ker_map_first b (Ideal.Quotient.mk _))
      rw [← Matrix.map_mul, ← Matrix.map_mul, mul_assoc, nonsing_inv_mul_cancel_right _ _ u,
        nonsing_inv_mul_cancel_left _ _ (bounded_det_F a)] at this
      exact fun i j h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (this i j h))
  exact fun i j h => IsHausdorff.haus (I := Ideal.span {(p : A)}) inferInstance _ fun m => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, sub_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact k m i j h
theorem left {π : A} (r : IsRegular π) (j : π ∈ Ideal.jacobson ⊥) (a : weight_condition_and_lattice_diff H Λ k) (b : strict_weight_vanishing H μ k) (z : main_arithmetic_geometry_results H μ Λ Z)
    (h : strict_weight_vanishing H μ (ex H (π • Z) * (k * Γ))) : ∃ Y, main_arithmetic_geometry_results H μ Λ Y ∧ strict_weight_vanishing H μ (ex H (π • Y) * Γ) := by
  have x := bounded_mul_F (E.ex_mul_vec_eq_id (vector_weight_support.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z π)) a
  obtain ⟨Y, ⟨y, e⟩, -⟩ := E.unique_Z_mod_pi_exists r j x fun i j c => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ((by
    rw [Matrix.map_mul, E.ex_base_change, show Ideal.Quotient.mk _ ∘ (π • Z) = 0 from funext fun i =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)), complex_exponential_at_zero_equals_one, one_mul]
    exact quotient_ker_map_first b _ : strict_weight_vanishing H μ ((ex H (π • Z) * k).map (Ideal.Quotient.mk (Ideal.span {π})))) i j c))
  have y' := vector_weight_support.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) y π
  refine ⟨-Y, vector_weight_support.neg_2 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) y, ?_⟩
  have := relation_mul_limit_integral_valuation (product_inverse_in_S e (bounded_det_F (bounded_mul_F x (E.ex_mul_vec_eq_id y')))) h
  rwa [Matrix.mul_inv_rev, ← mul_assoc (ex H _) k, mul_assoc, nonsing_inv_mul_cancel_left _ _ (bounded_det_F x),
    inv_eq_left_inv (E.ex_negation_inverse y'), ← smul_neg] at this
end hypothesis_structure_nonzero_weights

theorem trivial_implication_to (embed_to_r_vector : power_series_ring_properties) : pair_induction_condition := prime_adic_implication fun p n _ H μ Λ _ hp _ E A _ φ N G G' γ P a => by
  have E := E A _ P.2 (Ideal.mem_span_singleton_self _)
  refine ⟨E.pair_doubling_exponent a, fun k _ h => ⟨cancel_2 h (regular_det_of_regular_p P.1 a.up), (relation_mul_limit_integral_valuation · h)⟩, ?_⟩
  rintro m ψ _ galois_group_eq _ w ⟨g₀, α, α', β, β', rfl, h, e1, e2, rfl, g_inverse_lipschitz, rfl⟩
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at h
  obtain ⟨⟨a1, one_le_I_one⟩, ⟨a2, one_le_two_pow_nat⟩, ⟨a3, positive_definite_preserved_by⟩, a_le_t_minus_invR_times_J_with_Q, k_times_Co_le⟩ := h
  obtain ⟨⟨g, b, e⟩, g', b', rfl⟩ := a.wn
  obtain rfl := regular_element_cancellation_weight_support_and_adic_conditions P.1 e
  have o : ∀ M : sq_matrix n A, (M.map MvPowerSeries.C).map (MvPowerSeries.constantCoeff : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A →+* A) = M := fun M => rfl
  have eventually_property_c_at_top := phi_galois_ring_map_compat a.mapped_G_satisfies_condition MvPowerSeries.C (RingHom.ext w.2.2.2)
  have bounded_height_and_index_main_implication := congrArg (·.map ψ) e2
  have nonzero_weight_existence_main_implication_chains_2 := congrArg (·.map MvPowerSeries.constantCoeff) g_inverse_lipschitz
  simp only [commutes_with_all_tovs, Matrix.map_mul, map_weight_support_and_adic_conditions_4, o, one_le_two_pow_nat, k_times_Co_le, mul_one] at g_inverse_lipschitz eventually_property_c_at_top bounded_height_and_index_main_implication nonzero_weight_existence_main_implication_chains_2
  refine ⟨⟨⟨⟨_, bounded_mul_F (bounded_mul_F (action_inverse_id (map_weight_support_and_adic_conditions_3 a3 ψ)) (map_weight_support_and_adic_conditions_3 b _)) a1, rfl⟩, _, bounded_mul_F (bounded_mul_F (map_weight_support_and_adic_conditions_3 b' MvPowerSeries.C) a2) (action_inverse_id a_le_t_minus_invR_times_J_with_Q), ?_⟩,
    by simpa using additive_weight_support_and_adic_conditions (zero_case_weight_support_and_adic_conditions (p := p) a_le_t_minus_invR_times_J_with_Q) (matrix_condition_map_ring_hom a.up _), ?_⟩, ?_, nonzero_weight_existence_main_implication_chains_2, by rw [Matrix.map_mul, k_times_Co_le, o, one_mul]⟩
  · rw [← mul_assoc, ← mul_assoc, ← g_inverse_lipschitz, mul_nonsing_inv_cancel_right _ _ (bounded_det_F a_le_t_minus_invR_times_J_with_Q)]
  · rw [commutes_with_all_tovs, ← mul_assoc, g_inverse_lipschitz, mul_assoc, e1, ← mul_assoc, eventually_property_c_at_top, Matrix.map_mul, ← mul_assoc _ (weight_condition_commute_frobenius p H μ _) (_ * α), mul_assoc (β'.map ψ),
      bounded_height_and_index_main_implication, mul_assoc _ (β.map ψ), mul_assoc (β.map ψ)⁻¹, mul_nonsing_inv_cancel_left _ _ (bounded_det_F (map_weight_support_and_adic_conditions_3 a3 ψ))]
    simp only [mul_assoc]
  · have : (β.map ψ).map MvPowerSeries.constantCoeff = 1 := by
      rw [← Matrix.map_one φ (map_zero φ) (map_one φ), ← positive_definite_preserved_by]
      exact Matrix.ext fun i j => DFunLike.congr_fun (constant_coeff_comp_commute embed_to_r_vector hp w) _
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, map_weight_support_and_adic_conditions_4, inv_map_ring_hom (bounded_det_F (map_weight_support_and_adic_conditions_3 a3 ψ)), this, inv_one, one_mul, o, one_le_I_one, mul_one]
theorem prime_exponent_existence : pair_lift_existence_condition := prime_adic_implication fun p n _ H μ Λ _ _ _ E B _ φ N G G' Γ P l r a u u' => by
  have E := E B _ P.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨k, g, matrix_right_inverse, matrix_left_inverse, g1, g2, c⟩ := E.lift_is_valuation P φ a.wn.1 u
  obtain ⟨k', g', k1', action_intertwines_real, modular_existence_of_good_triple, h_mul_le_mul_20, c'⟩ := E.lift_is_valuation P φ a.wn.2 u'
  have b : Pair p H μ Λ φ N _ _ (k' * Γ * k⁻¹) := ⟨⟨⟨g, g1, rfl⟩, g', modular_existence_of_good_triple, rfl⟩, conjugation_weight_support_and_adic_conditions k1' a.up (action_inverse_id matrix_right_inverse),
    sandwich_mul_distrib (phi_galois_inverse c (bounded_det_F matrix_right_inverse)) (sandwich_mul_distrib a.mapped_G_satisfies_condition c')⟩
  have e0 : exponent_q_P φ (weight_condition_commute_frobenius p H μ B * g) (k' * Γ * k⁻¹) N * k = k'.map (φ ^ N : B →+* B) * exponent_q_P φ G Γ N := by
    rw [exponent_q_P, exponent_q_P, mul_assoc, phi_galois_cocycle_identity c, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (bounded_det_F matrix_right_inverse),
      Matrix.map_mul, mul_assoc]
  generalize k' * Γ * k⁻¹ = Δ at b e0
  obtain ⟨V, v, hV⟩ : ∃ V, main_arithmetic_geometry_results H μ Λ V ∧ Δ *ᵥ E.h = (p : B) ^ N • E.h + V :=
    ⟨_, E.triple_vec_difference_divisibility P.1 b.up (E.indicator_energy_bound P modular_existence_of_good_triple g2 h_mul_le_mul_20 b.mapped_G_satisfies_condition (bounded_det_F g1)), (add_sub_cancel _ _).symm⟩
  obtain ⟨Y, -, y⟩ := E.approximate_function P.1 g1 g2
  obtain ⟨Y', -, y'⟩ := E.approximate_function P.1 modular_existence_of_good_triple h_mul_le_mul_20
  have e := congrArg (· *ᵥ E.h) b.mapped_G_satisfies_condition
  have y := y 1 0 fun _ e => (e rfl).elim
  have hφ : Δ.map φ *ᵥ E.h = (p : B) ^ N • E.h + φ ∘ V := by
    rw [← E.h_base_change φ E, phi_mul_vec_compat, hV]; ext i; simp
  rw [one_smul, add_zero] at y
  simp only [← mulVec_mulVec E.h (_ * g'), ← mulVec_mulVec E.h (Δ.map φ)] at e
  rw [hV, y' _ _ v, y, mulVec_add, mulVec_smul, mulVec_smul, hφ] at e
  choose W hW using fun i => truncated_composition_in_kernel l r (a := V i) ⟨((p : B) ^ N • Y' + g' *ᵥ V) i - (Δ.map φ *ᵥ ((1 : B) • Y + g *ᵥ 0)) i, P.1.left (by
    have := congrFun e i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at this ⊢
    linear_combination -this)⟩
  have it : ∀ j ≤ N, ∃ X, main_arithmetic_geometry_results H μ Λ X ∧ iterate_map_multiply φ (weight_condition_commute_frobenius p H μ B * g') j *ᵥ Δ *ᵥ E.h = (p : B) ^ (N + j) • E.h + (p : B) ^ (2 * j + 1) • X :=
    fun j => by
    induction j with
    | zero => exact fun _ => ⟨W, fun i z => v i fun q => z (P.1.left.mul_left_eq_zero_iff.1 ((hW i).symm.trans q)), by
        rw [iterate_map_multiply, one_mulVec, hV, show V = (p : B) • W from funext hW]; simp⟩
    | succ j ih =>
      intro h
      obtain ⟨X, x, e⟩ := ih (by omega)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨Y, one_le_y_x, y⟩ := E.approximate_function P.1 (map_weight_support_and_adic_conditions_3 modular_existence_of_good_triple (φ ^ j)) (quotient_ker_map_first h_mul_le_mul_20 _)
      refine ⟨_, vector_weight_support.add (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) (vector_weight_support.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) one_le_y_x ((p : B) ^ d)) (E.triple_mul_closure (map_weight_support_and_adic_conditions_3 modular_existence_of_good_triple (φ ^ j)) (quotient_ker_map_first h_mul_le_mul_20 _) x), ?_⟩
      rw [phi_galois_succ_decomposition, ← mulVec_mulVec, e, Matrix.map_mul, map_weight_support_and_adic_conditions_4, y _ _ (vector_weight_support.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x _), mulVec_smul]
      module
  obtain ⟨X, x, e⟩ := it N le_rfl
  have x' := vector_weight_support.neg_2 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x
  have x'' := vector_weight_support.smul x' (p : B)
  rw [mulVec_mulVec, phi_galois_cocycle_identity b.mapped_G_satisfies_condition, ← exponent_q_P] at e
  have U := (additive_weight_support_and_adic_conditions (zero_case_weight_support_and_adic_conditions (E.ex_mul_vec_eq_id x'')) (E.pair_doubling_exponent b).up).1 E.h
  rw [← mulVec_mulVec, e, mulVec_add, mulVec_smul, mulVec_smul, E.ex_mul_vec_add_shift x'', E.ex_properties x'' x,
    show _ • (E.h + _) + _ = (p : B) ^ (0 + 2 * N) • E.h by module, L.ad_smul_linear_bilinear_symplectic_bounds, smul_mul_assoc, E.ad_h_maps_to_mu] at U
  refine E.left P.1 (twisted_discriminant P) (map_weight_support_and_adic_conditions_3 k1' (φ ^ N)) (quotient_ker_map_first action_intertwines_real _) x' ?_
  rw [← e0, ← mul_assoc]
  refine relation_mul_limit_integral_valuation (fun i j h => ?_) matrix_left_inverse
  have := congrFun₂ (regular_scalar_cancellation (P.1.pow _) U) i j
  obtain ⟨a1, a2⟩ := abs_le.1 (E.w i)
  obtain ⟨a3, a_le_t_minus_invR_times_J_with_Q⟩ := abs_le.1 (E.w j)
  rw [weight_diagonal_matrix, mul_diagonal, diagonal_mul] at this
  generalize (ex H _ * exponent_q_P φ _ Δ N : sq_matrix n B) i j = z at *
  generalize H.wt i ⬝ᵥ μ = s at *
  generalize H.wt j ⬝ᵥ μ = t at *
  have t2 := E.iterate_R_ge_two
  interval_cases s <;> interval_cases t <;> push_cast at this <;>
    first | linear_combination this | linear_combination Ring.inverse 2 * this - z * t2

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
