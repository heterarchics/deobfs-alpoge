import Proofs.integral_projection_lift
import Proofs.bounded_field_degree_2
import Proofs.bounded_integer_encoding
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A
open Matrix Finset Polynomial almost_complex_lattice_automorphic.L Module NumberField H IntermediateField
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 : nat_le_mul_class D.n} {x : vec_2 D.n ℝ}
theorem freiman_szemeredi_weight_existence (k : ℕ) : fast_growing_bounds_algebraic.Y.root_system_parameters (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds k) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun (K : ℕ) => ∀ S : Finset ℂ, S.card ≤ k → ∃ w : ℂ → ℤ, (∀ b, w b ∈ I K) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b = c ↔ w a + w b = w c :=
  ⟨8 ^ 4 ^ k, fast_growing_bounds_algebraic.evaluation_dense_subset.bounded_integer_weight_on_finite_complex_set k⟩
theorem analytic_interpolation_bound (wr : central_element_fixed_point) (D : data_bundle_almost_complex_lattice_automorphic) : fast_growing_bounds_algebraic.Y.root_system_parameters (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds D) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun c => ∀ 𝔱 x π, is_maximal_toroidal_subalgebra D 𝔱 x → good_pair_structure_good_pair_approximation 𝔱 π → ∃ h E, SolutionBundle D.L c h E ∧ E 0 = mod_p_ring_hom ℂ π := by
  classical
  refine (freiman_szemeredi_weight_existence (D.n + 1)).compose_bounded_search_witness fun c hc 𝔱 x π mt ⟨p1, p2, two_pow_le_ack_three⟩ => ?_
  obtain ⟨t, m, l⟩ := (wr D 𝔱 x mt).2
  have ad_orthogonality : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a u b v => (mt.2 b).1 v a u
  have s := minpoly_separable_from_orthogonality (connectedComponentIn_subset _ _ mt.1.1) (commutes_with_span mt.1.2.2 fun a u => ad_orthogonality a u _ m)
  have pc := congrArg (mod_p_ring_hom ℂ) (two_pow_le_ack_three _ m)
  have ack_monotone_add := ad_commutes_with_algebra_map (L := D.L) ℂ (cast_vec_int_to_rat t)
  have hU := ad_orthogonality _ m
  generalize ad D.L ℚ (cast_vec_int_to_rat t) = A at s l pc ack_monotone_add hU
  have h := (complex_roots_split_minpoly s).mono (insert_erase_subset 0 _)
  have height_zero_real : ∀ b ∈ (exists_root_at_places A).erase 0, ∃ v ≠ 0, mod_p_ring_hom ℂ A *ᵥ v = b • v := fun b u => root_gives_eigenvector (mem_of_mem_erase u)
  have c1 := pred_card_le_card_erase (s := exists_root_at_places A) (a := 0)
  have c0 := (card_erase_le (a := 0)).trans (complex_roots_card_le_dim (A := A))
  have n0 := notMem_erase 0 (exists_root_at_places A)
  rw [← complex_roots_card_eq_degree s] at l
  generalize (exists_root_at_places A).erase 0 = T at h height_zero_real c1 c0 n0
  obtain ⟨w, option_to_index, hw⟩ := hc (insert 0 T) ((card_insert_le _ _).trans (by omega))
  have z0 := mem_insert_self 0 T
  have w_is_grade_zero : w 0 = 0 := by simpa using (hw 0 z0 0 z0 0 z0).1 (add_zero _)
  have wi : ∀ a ∈ insert 0 T, ∀ b ∈ insert 0 T, w a = w b → a = b := fun a u b v e => by
    simpa using (hw a u 0 z0 b v).2 (by rw [w_is_grade_zero, add_zero, e])
  have le : ∀ b, mod_p_ring_hom ℂ A * probability_x (insert 0 T) A b = b • probability_x _ A b := fun b => mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, h.span_covers_top, smul_mulVec])
  have R : eigendecomposition_data (mod_p_ring_hom ℂ A) (insert 0 T) id (probability_x (insert 0 T) A) := ⟨fun _ _ => id, h.one_2, le, fun b => by
    have := ((commute_X (Lagrange.basis (insert 0 T) id b)).map (aeval (mod_p_ring_hom ℂ A))).eq
    rw [aeval_X] at this
    exact this.symm.trans (le b)⟩
  let V : M D.n ℚ → ℂ → Submodule ℂ (Fin D.n → ℂ) := fun g b => LinearMap.eqLocus (toLin' (mod_p_ring_hom ℂ g)) (b • LinearMap.id)
  have range_e_mulvec_iff_fixed : ∀ g b v, v ∈ V g b ↔ mod_p_ring_hom ℂ g *ᵥ v = b • v := fun _ _ _ => Iff.rfl
  have tt : ∑ b ∈ insert 0 T, finrank ℂ (V A b) = D.n := Nat.cast_injective (R := ℂ) (by
    have := congrArg trace h.one_2
    rw [trace_sum, trace_one, Fintype.card_fin] at this
    rw [← this, Nat.cast_sum]
    exact sum_congr rfl fun b m => (LinearMap.IsProj.trace ⟨h.span_covers_top b, fun v => lagrange_interp_eigenvalue_identity m⟩).symm.trans (trace_toLin'_eq _))
  have r1 : ∀ b ∈ T, 1 ≤ finrank ℂ (V A b) := fun b m =>
    let ⟨v, v0, e⟩ := height_zero_real b m; finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, e⟩, fun z => v0 (congrArg Subtype.val z)⟩
  have s1 := sum_le_sum r1
  have u1 : finrank ℚ 𝔱 ≤ finrank ℂ ↥(V A 0 ⊓ V π 1) := rank_bounded_by_card fun a m => ⟨(range_e_mulvec_iff_fixed _ _ _).2 (by
    rw [matrix_mul_commutes_with_complexification_matrix_eigenvalue_integrality, hU a m, zero_smul]; exact funext fun _ => map_zero _), (range_e_mulvec_iff_fixed _ _ _).2 (by rw [matrix_mul_commutes_with_complexification_matrix_eigenvalue_integrality, p2 a m, one_smul])⟩
  have double_submodule_via_product := Submodule.finrank_mono (inf_le_left (a := V A 0) (b := V π 1))
  have c2 := card_eq_sum_ones T
  rw [sum_insert n0] at tt
  have e0 : probability_x (insert 0 T) A 0 = mod_p_ring_hom ℂ π := by
    have := Submodule.eq_of_le_of_finrank_le (inf_le_left (a := V A 0) (b := V π 1)) (by omega)
    rw [map_mul, map_mul] at pc
    refine Eq.trans (mulVec_injective (funext fun v => ?_)) ((R.special_perm_commutes_with_product pc 0).trans (mulVec_injective (funext fun v => ?_)))
    · rw [← mulVec_mulVec, (range_e_mulvec_iff_fixed _ _ _).1 (this.ge (h.span_covers_top 0 v)).2, one_smul]
    · rw [← mulVec_mulVec, lagrange_interp_eigenvalue_identity z0 (by rw [mulVec_mulVec, ← map_mul, show A * π = 0 from mulVec_injective (funext fun z => by
        rw [← mulVec_mulVec, hU _ (p1 z),  zero_mulVec]), map_zero, zero_mulVec, zero_smul])]
  obtain ⟨δ, d1⟩ : ∃ δ, ∀ b ∈ insert 0 T, δ * probability_x (insert 0 T) A b = (w b : ℂ) • probability_x (insert 0 T) A b :=
    ⟨∑ b ∈ insert 0 T, (w b : ℂ) • probability_x _ A b, fun b u => by
      rw [sum_mul, sum_eq_single_of_mem b u fun a _ z => by rw [smul_mul_assoc, R.eigenspace_product_zero z, smul_zero], smul_mul_assoc, R.P_idempotent]⟩
  have d2 := R.special_perm_commutes_with_product (κ := δ) (R.ext fun b u => by rw [mul_assoc, mul_assoc, le, d1 b u, mul_smul_comm, mul_smul_comm, le, d1 b u, smul_comm])
  have d3 : ∀ b ∈ insert 0 T, ∀ v, mod_p_ring_hom ℂ A *ᵥ v = b • v → δ *ᵥ v = (w b : ℂ) • v := fun b u v e => by
    rw [← lagrange_interp_eigenvalue_identity u e, mulVec_mulVec, d1 b u, smul_mulVec]
  obtain ⟨y, rfl⟩ := derivation_is_inner_simultaneous_diagonalization_lie D.mem (δ := δ) (h.ext (f := ad_linear_map_simultaneous_diagonalization_lie D.L ℂ ∘ₗ toLin' δ)
    (f' := (LinearMap.mulLeft ℂ δ - LinearMap.mulRight ℂ δ) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ) fun a admissible_from_relation u exists_derivative_operator => mulVec_injective (funext (h.ext
      (f := toLin' (ad D.L ℂ (δ *ᵥ u))) (f' := toLin' (δ * ad D.L ℂ u - ad D.L ℂ u * δ)) fun b graded_alg_hom_iterated v ev => by
        have e : mod_p_ring_hom ℂ A *ᵥ ad D.L ℂ u *ᵥ v = (a + b) • ad D.L ℂ u *ᵥ v := by
          rw [ack_monotone_add] at exists_derivative_operator ev ⊢
          rw [twisted_discriminant, exists_derivative_operator, ev, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, add_smul]
        rw [toLin'_apply, toLin'_apply, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, d3 a admissible_from_relation u exists_derivative_operator, d3 b graded_alg_hom_iterated v ev, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec,
          mulVec_smul]
        by_cases z : ad D.L ℂ u *ᵥ v = 0
        · simp [z]
        · rw [d3 _ (h.lift_zero_mem e z) _ e, ← (hw a admissible_from_relation b graded_alg_hom_iterated _ (h.lift_zero_mem e z)).1 rfl, Int.cast_add, add_smul, add_sub_cancel_right])))
  have fb : ∀ b ∈ insert 0 T, ∑ a ∈ insert 0 T with w a = w b, probability_x (insert 0 T) A a = probability_x _ A b := fun b u =>
    sum_eq_single_of_mem b (mem_filter.2 ⟨u, rfl⟩) fun a v z => absurd (wi a (mem_filter.1 v).1 b u (mem_filter.1 v).2) z
  have f_i_nonzero := (fb 0 z0).trans e0
  rw [w_is_grade_zero] at f_i_nonzero
  refine ⟨y, fun i => ∑ a ∈ insert 0 T with w a = i, probability_x (insert 0 T) A a, ⟨⟨Int.cast_injective,
    (sum_fiberwise_of_maps_to (fun b _ => option_to_index b) _).trans h.one_2, fun i => ?_, fun i => ?_⟩, fun i z => ?_, fun a => ?_⟩, f_i_nonzero⟩
  · rw [mul_sum, smul_sum]
    exact sum_congr rfl fun a v => (mem_filter.1 v).2 ▸ d1 a (mem_filter.1 v).1
  · rw [sum_mul, smul_sum]
    exact sum_congr rfl fun a v => (mem_filter.1 v).2 ▸ (d2 a).symm.trans (d1 a (mem_filter.1 v).1)
  · by_cases o : ∃ b ∈ insert 0 T, w b = i
    swap
    · rw [filter_false_of_mem fun b u e => o ⟨b, u, e⟩]
      simp
    obtain ⟨b, u, rfl⟩ := o
    have m := (mem_insert.1 u).resolve_left fun e => z (e ▸ w_is_grade_zero)
    obtain ⟨v, -, k⟩ := finrank_eq_one_iff'.1 ((sum_eq_sum_iff_of_le r1).1 (by omega) b m).symm
    choose r hr using fun a => k ⟨_, h.span_covers_top b (Pi.single a 1)⟩
    have : ∀ a a', probability_x (insert 0 T) A b a a' = r a' * v.1 a := fun a a' => by simpa using (congrFun (congrArg Subtype.val (hr a')) a).symm
    intro a a' b b'
    rw [fb _ u, this, this, this, this]
    ring
  · rw [f_i_nonzero, show (mod_p_ring_hom ℂ π)ᵀ a = algebraMap ℚ ℂ ∘ (π *ᵥ Pi.single a 1) by rw [mulVec_single_one]; rfl, ← ad_commutes_with_algebra_map, ← map_mul,
      show _ * π = 0 from mulVec_injective (funext fun z => by rw [← mulVec_mulVec, ad_orthogonality _ (p1 _) _ (p1 z), zero_mulVec]), map_zero]
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A
