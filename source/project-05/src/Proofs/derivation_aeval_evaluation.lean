module
public import Proofs.dual_matrix_derivation
public import Proofs.poly_eval_derivation_identities
public import Proofs.integral_coefficient_vanishing
public import Proofs.valuation_extension_transfer
public import Proofs.transcendence_degree_derivation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.implication_chain_ab
open MvPolynomial gluing_data_structure_derivation_height_main

variable (S : number_field_setup) {K : Type} [Field K] [Algebra S.k K] {o : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K}

theorem derivation_evaluation_formula_derivation_aeval_identities (hgen : S.ω.good_point_condition_good_points_derivations o ζ) (Φ : S.ω.good_basis_structure_derivation_height_main o ζ)
    {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅) (h_transitive : ζ b ≠ 0)
    (d : Fin S.ω.g → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k)
    (hd : ∀ i l, ∑ a, algebraMap S.k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (d a l) = Φ.D i (ζ l / ζ b))
    {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀] {Z : S.G.pointed_stalk_hom K₀}
    (morphism_evaluation_at_points : S.frobenius_twisted_vector Z = Set.univ) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (x : Fin (S.r + 1) → L) (hx : S.ω.base_point_condition b x) (D : Derivation S.E L L) (l : Fin (S.r + 1)) :
    D (x l) = ∑ a, S.ω.gen_element_of_index_schanuel_main_existence a b x D * aeval x (d a l) := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  let N := Finset.univ.sup fun p : Fin S.ω.g × Fin (S.r + 1) => (d p.1 p.2).totalDegree
  choose polynomial_hom_add_variable h_is_unit_diff using fun a m => exists_homogeneous_component_matching_at_coordinate (d a m) b N
    (Finset.le_sup (f := fun p : Fin S.ω.g × Fin (S.r + 1) => (d p.1 p.2).totalDegree) (Finset.mem_univ (a, m)))
  obtain ⟨fin_prefix, hxP⟩ : ∃ P : S.G.pointed_stalk_hom L, P.compatibility_condition_extension_data_boundedness x :=
    pointed_stalk_hom.common_zero_gives_projective_point S.homogeneous hx.2.2 ⟨b, hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
  obtain ⟨o₁, e, he, h_result_4⟩ : ∃ o₁ e, S.ω.base_point_condition o₁ e ∧ (0 : S.G.pointed_stalk_hom S.E).compatibility_condition_extension_data_boundedness e :=
    pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous _
  have h_z_nonneg : Z.structure_equivalence_under_substitution S.E (0 : S.G.pointed_stalk_hom S.E) := by
    have : (0 : S.G.pointed_stalk_hom S.E) ∈ S.frobenius_twisted_vector Z := by rw [morphism_evaluation_at_points]; trivial
    exact this
  have h_ev_and_height_bound : Z.1.rep o₁ ≠ 0 := h_z_nonneg.ne_zero_of_equiv (pointed_stalk_hom.representative_satisfies_representative_relation Z) h_result_4 (by rw [he.2.1]; exact one_ne_zero)
  obtain ⟨w, h_w_def_2⟩ : ∃ w, w = (Z.1.rep o₁)⁻¹ • Z.1.rep := ⟨_, rfl⟩
  have h_morphism_eval_2 : Z.compatibility_condition_extension_data_boundedness w := h_w_def_2 ▸ (pointed_stalk_hom.representative_satisfies_representative_relation Z).smul (inv_ne_zero h_ev_and_height_bound)
  have hwo : w o₁ = 1 := by simp [h_w_def_2, h_ev_and_height_bound]
  have hwc : S.ω.base_point_condition o₁ w := ⟨he.1, hwo, fun i => h_morphism_eval_2.system_aeval_vanishing S.homogeneous i⟩
  have hwe : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval w q = 0 → aeval e q = 0 :=
    (pointed_stalk_hom.base_change_iff_aeval_vanishing h_morphism_eval_2 h_result_4 hwo he.2.1).1 h_z_nonneg
  obtain ⟨M, _, _, _, _, i₀, i₁, hi⟩ := tensor_product_transcendence_degree.embed_two_extensions_into_common_field S.k S.E K₀ L
  have hswap : Function.Injective (Algebra.TensorProduct.productMap i₁ i₀) := by
    have e' : Algebra.TensorProduct.productMap i₁ i₀ =
        (Algebra.TensorProduct.productMap i₀ i₁).comp (Algebra.TensorProduct.comm S.E L K₀).toAlgHom :=
      Algebra.TensorProduct.ext' fun a c => by simp [mul_comm]
    rw [e']
    exact hi.comp (Algebra.TensorProduct.comm S.E L K₀).injective
  obtain ⟨matrix_entrywise_differentiable_analytic_growth_bounds_2, h_derivation_lift, obtain_third⟩ := polynomial_map_valuation.derivation_lift_to_tensor_product i₀ i₁ hi 0 D
  have hX : (S.G.map S.homogeneous (i₁.restrictScalars S.k) fin_prefix).compatibility_condition_extension_data_boundedness fun m => i₁ (x m) :=
    S.G.base_change_map_ideal_hom_spec S.homogeneous _ hxP
  have hW : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z).compatibility_condition_extension_data_boundedness fun m => i₀ (w m) :=
    S.G.base_change_map_ideal_hom_spec S.homogeneous _ h_morphism_eval_2
  generalize h_ratio_quantity_eq : S.G.map S.homogeneous (i₁.restrictScalars S.k) fin_prefix = exp_bound_exponential_bounds_separability_subfields at hX
  generalize h_span : S.G.map S.homogeneous (i₀.restrictScalars S.k) Z = dirichlet_finite_generation_span_products at hW
  have h_det_is_unit : S.frobenius_twisted_vector (exp_bound_exponential_bounds_separability_subfields - dirichlet_finite_generation_span_products) = Set.univ := by
    obtain ⟨ex, hex⟩ := step_unconditional_bound_a.valuation_extension_exists_algebraic_independence_transfer_and_valuation_extension S fin_prefix
    refine Set.eq_univ_of_forall fun p => ?_
    have h1 : Z.structure_equivalence_under_substitution S.E (ex - p) := by
      have : ex - p ∈ S.frobenius_twisted_vector Z := by rw [morphism_evaluation_at_points]; trivial
      exact this
    have := gluing_data_structure_derivation_height_main.group_structure_data.difference_of_maps_in_ideal S.G S.homogeneous i₁ i₀ hswap hex h1
    rw [h_ratio_quantity_eq, h_span, sub_sub_cancel] at this
    exact this
  let alg_closure := AlgebraicClosure K
  let h_ring_hom_2 : S.E →ₐ[S.k] alg_closure := IsAlgClosed.lift
  letI : Algebra S.E alg_closure := h_ring_hom_2.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E alg_closure := IsScalarTower.of_algebraMap_eq fun c => (h_ring_hom_2.commutes c).symm
  have mv_poly_property : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k,
      aeval (fun m => algebraMap K alg_closure (ζ m)) q = algebraMap K alg_closure (aeval ζ q) := fun q =>
    tensor_product_transcendence_degree.aeval_alg_hom_commute (IsScalarTower.toAlgHom S.k K alg_closure) ζ q
  have h_base_point_5 : S.ω.base_point_condition o fun m => algebraMap K alg_closure (ζ m) :=
    ⟨hgen.1.1, show algebraMap K alg_closure (ζ o) = 1 by rw [hgen.1.2.1, map_one], fun i => by rw [mv_poly_property, hgen.1.2.2 i, map_zero]⟩
  obtain ⟨Z₁, finite_reindex_prop⟩ : ∃ P : S.G.pointed_stalk_hom alg_closure, P.compatibility_condition_extension_data_boundedness fun m => algebraMap K alg_closure (ζ m) :=
    pointed_stalk_hom.common_zero_gives_projective_point S.homogeneous h_base_point_5.2.2 ⟨o, h_base_point_5.1, by simp [hgen.1.2.1]⟩
  have h_struct_equiv : (exp_bound_exponential_bounds_separability_subfields - dirichlet_finite_generation_span_products).structure_equivalence_under_substitution S.E Z₁ := step_unconditional_bound_a.valuation_extension_universal S h_det_is_unit alg_closure Z₁
  have y_in_orbit : (exp_bound_exponential_bounds_separability_subfields - dirichlet_finite_generation_span_products).1.rep o ≠ 0 :=
    h_struct_equiv.ne_zero_of_equiv (pointed_stalk_hom.representative_satisfies_representative_relation _) finite_reindex_prop (by simp [hgen.1.2.1])
  obtain ⟨y, h_y_def_2⟩ : ∃ y, y = ((exp_bound_exponential_bounds_separability_subfields - dirichlet_finite_generation_span_products).1.rep o)⁻¹ • (exp_bound_exponential_bounds_separability_subfields - dirichlet_finite_generation_span_products).1.rep := ⟨_, rfl⟩
  have h_compat_bounded_6 : (exp_bound_exponential_bounds_separability_subfields - dirichlet_finite_generation_span_products).compatibility_condition_extension_data_boundedness y := h_y_def_2 ▸ (pointed_stalk_hom.representative_satisfies_representative_relation _).smul (inv_ne_zero y_in_orbit)
  have hyo : y o = 1 := by simp [h_y_def_2, y_in_orbit]
  have h2 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval y q = 0 → aeval ζ q = 0 := by
    intro q hq
    have h := (pointed_stalk_hom.base_change_iff_aeval_vanishing h_compat_bounded_6 finite_reindex_prop hyo h_base_point_5.2.1).1 h_struct_equiv (MvPolynomial.map (algebraMap S.k S.E) q)
      (by rw [aeval_map_algebraMap]; exact hq)
    rw [aeval_map_algebraMap, mv_poly_property] at h
    exact (map_eq_zero_iff _ (algebraMap K alg_closure).injective).1 h
  have h1 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval ζ q = 0 → aeval y q = 0 := by
    intro q hq
    obtain ⟨q', hq', homogeneous_form_eval_diophantine_approximation_main_2⟩ := exists_homogeneous_component_matching_at_coordinate q o _ le_rfl
    have h0 : aeval ζ q' = 0 := by rw [homogeneous_form_eval_diophantine_approximation_main_2 K ζ hgen.1.2.1, hq]
    have h3 := hgen.2.2 M (exp_bound_exponential_bounds_separability_subfields - dirichlet_finite_generation_span_products) q' _ hq' h0
    rw [← homogeneous_form_eval_diophantine_approximation_main_2 M y hyo, h_y_def_2, tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq', h3, mul_zero]
  obtain ⟨κ, hκ⟩ := field_iso_from_adjoin ζ hgen.2.1 y h1 h2
  have hyb : y b ≠ 0 := by
    rw [← hκ b]
    exact (map_ne_zero κ).2 h_transitive
  have hyc : ∀ m, y m / y b = κ (ζ m / ζ b) := fun m => by rw [map_div₀, hκ, hκ]
  have h_continuous_ext : (exp_bound_exponential_bounds_separability_subfields - dirichlet_finite_generation_span_products).compatibility_condition_extension_data_boundedness fun m => κ (ζ m / ζ b) := by
    have : (fun m => κ (ζ m / ζ b)) = (y b)⁻¹ • y := funext fun m => by
      rw [← hyc]
      simp [div_eq_inv_mul]
    rw [this]
    exact h_compat_bounded_6.smul (inv_ne_zero hyb)
  have base_point_condition_2 : S.ω.base_point_condition b fun m => κ (ζ m / ζ b) :=
    ⟨hb, show κ (ζ b / ζ b) = 1 by rw [div_self h_transitive, map_one], fun i => h_continuous_ext.system_aeval_vanishing S.homogeneous i⟩
  have complex_sign_to_zmod2 : ∀ a, S.ω.gen_element_of_index_schanuel_main_existence a b (fun m => κ (ζ m / ζ b)) (matrix_entrywise_differentiable_analytic_growth_bounds_2.restrictScalars S.k) =
      i₁ (S.ω.gen_element_of_index_schanuel_main_existence a b x D) := by
    intro a
    have e1 := S.G.p_map_decomposition S.homogeneous a (matrix_entrywise_differentiable_analytic_growth_bounds_2.restrictScalars S.k) h_continuous_ext base_point_condition_2
    have e2 := S.G.monic_preserved_under_field_map S.homogeneous (i₁.restrictScalars S.k) a (D.restrictScalars S.k)
      (matrix_entrywise_differentiable_analytic_growth_bounds_2.restrictScalars S.k) (fun t => obtain_third t) fin_prefix
    have eval_rename_sum_inr_eq_aeval_map := S.G.monic_preserved_under_field_map S.homogeneous (i₀.restrictScalars S.k) a 0 (matrix_entrywise_differentiable_analytic_growth_bounds_2.restrictScalars S.k)
      (fun t => by simpa using h_derivation_lift t) Z
    have bounded_rational_projection_from_linear_map : S.G.submodule_x S.homogeneous a (0 : Derivation S.k K₀ K₀) Z = 0 := by
      rw [S.G.p_map_decomposition S.homogeneous a _ h_morphism_eval_2 hwc]
      simp [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence]
    rw [h_ratio_quantity_eq] at e2
    rw [h_span, bounded_rational_projection_from_linear_map, map_zero] at eval_rename_sum_inr_eq_aeval_map
    rw [← e1, map_sub, e2, eval_rename_sum_inr_eq_aeval_map, sub_zero, S.G.p_map_decomposition S.homogeneous a _ hxP hx]
    rfl
  have rep_in_lattice : (0 : S.G.pointed_stalk_hom L).compatibility_condition_extension_data_boundedness fun m => algebraMap S.E L (e m) := by
    have := S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) h_result_4
    rw [map_zero] at this
    exact this
  obtain ⟨j, l₀, hjl⟩ := S.G.complete L fin_prefix (0 : S.G.pointed_stalk_hom L) x _ hxP rep_in_lattice
  have hu : fin_prefix.compatibility_condition_extension_data_boundedness fun m => aeval (Sum.elim x fun m => algebraMap S.E L (e m)) (S.G.law j m) := by
    have h := S.G.sound L fin_prefix (0 : S.G.pointed_stalk_hom L) x _ hxP rep_in_lattice j l₀ hjl
    have h' : (fin_prefix - 0).compatibility_condition_extension_data_boundedness _ := h
    rw [sub_zero] at h'
    exact h'
  obtain ⟨c, hc, h_tendsto_sum⟩ := hxP.kernel_eq_image_pi_smul hu
  let Λ : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m)
  let J : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    ∑ t, C (D (x t)) * aeval (Sum.elim (fun t => C (x t)) X) (pderiv (Sum.inl t) (S.G.law j m))
  let v : Fin S.ω.g → L := fun a => S.ω.gen_element_of_index_schanuel_main_existence a b x D
  let Q : MvPolynomial (Fin (S.r + 1)) L :=
    (J l * Λ b - Λ l * J b) * Λ b ^ N - Λ b ^ 2 * ∑ a, C (v a) * aeval Λ (polynomial_hom_add_variable a l)
  have h_sum_elim_eq_2 : ∀ (A : Type) [CommRing A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (fun s => φ (Sum.elim (fun t => C (x t)) X s)) = Sum.elim (fun t => φ (C (x t))) fun s => φ (X s) :=
    fun A _ φ => funext fun s => by cases s <;> rfl
  have hΛ : ∀ (A : Type) [CommRing A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ m,
        φ (Λ m) = aeval (Sum.elim (fun t => φ (C (x t))) fun s => φ (X s)) (S.G.law j m) := by
    intro A _ _ φ hφ m
    rw [show Λ m = aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m) from rfl, ring_hom_commutes_with_aeval_derivation_aeval_identities φ hφ, h_sum_elim_eq_2]
  have key : ∀ (A : Type) [Field A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ Δ : Derivation S.k A A,
      (∀ t, Δ (φ (C t)) = φ (C (D t))) → (∀ s, Δ (φ (X s)) = 0) → φ (Λ b) ≠ 0 →
      φ Q = φ (Λ b) ^ (N + 2) * (Δ (φ (Λ l) / φ (Λ b)) -
        ∑ a, φ (C (v a)) * aeval (fun m => φ (Λ m) / φ (Λ b)) (d a l)) := by
    intro A _ _ φ hφ Δ disc_ne_zero_2 h_delta_bound_11 corollary_Q
    have left_kernel_of_one_minus_eps : ∀ m, φ (J m) = Δ (φ (Λ m)) := by
      intro m
      rw [show Λ m = aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m) from rfl,
        derivation_of_aeval_formula_derivation_aeval_identities φ hφ Δ D disc_ne_zero_2 h_delta_bound_11 x]
      simp only [J, map_sum, map_mul]
    have hq := derivation_quotient_identity_derivation_aeval_identities Δ (fun m => φ (Λ m)) corollary_Q N (fun a => d a l) (fun a => polynomial_hom_add_variable a l)
      (fun a => h_is_unit_diff a l) (fun a => φ (C (v a))) l
    beta_reduce at hq
    rw [← hq]
    simp only [Q, map_sub, map_mul, map_pow, map_sum, left_kernel_of_one_minus_eps, ring_hom_commutes_with_aeval_derivation_aeval_identities φ hφ]
  let h_eval_hom : MvPolynomial (Fin (S.r + 1)) L →+* M := eval₂Hom (i₁ : L →+* M) fun s => i₀ (w s)
  let h_galois_embedding : MvPolynomial (Fin (S.r + 1)) L →+* L := eval₂Hom (RingHom.id L) fun s => algebraMap S.E L (e s)
  have h_algebra_map_comm : ∀ c : S.k, h_eval_hom (C (algebraMap S.k L c)) = algebraMap S.k M c := fun c => by
    simp [h_eval_hom, IsScalarTower.algebraMap_apply S.k S.E L, IsScalarTower.algebraMap_apply S.k S.E M]
  have h_phi_eq_i : ∀ c : S.k, h_galois_embedding (C (algebraMap S.k L c)) = algebraMap S.k L c := fun c => by simp [h_galois_embedding]
  have sl_condition : ∀ P : MvPolynomial (Fin (S.r + 1)) L, h_eval_hom P = 0 → h_galois_embedding P = 0 := fun P hP =>
    zero_transfer_across_embeddings i₁ i₀ hi w e hwe P hP
  have h_apply_eq_scaled : ∀ m, h_galois_embedding (Λ m) = c * x m := by
    intro m
    rw [hΛ L h_galois_embedding h_phi_eq_i]
    have := congrFun h_tendsto_sum m
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    have slope_eq_lambda : (Sum.elim (fun t => h_galois_embedding (C (x t))) fun s => h_galois_embedding (X s)) =
        Sum.elim x fun m => algebraMap S.E L (e m) := by
      funext s
      cases s <;> simp [h_galois_embedding]
    rw [slope_eq_lambda]
  have h_even_condition : ∀ m, h_eval_hom (Λ m) = aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := by
    intro m
    rw [hΛ M h_eval_hom h_algebra_map_comm]
    have slope_eq_lambda : (Sum.elim (fun t => h_eval_hom (C (x t))) fun s => h_eval_hom (X s)) =
        Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s) := by
      funext s
      cases s <;> simp [h_eval_hom]
    rw [slope_eq_lambda]
  have hcb : h_galois_embedding (Λ b) = c := by rw [h_apply_eq_scaled, hx.2.1, mul_one]
  have hMb : h_eval_hom (Λ b) ≠ 0 := fun h0 => hc (hcb ▸ sl_condition _ h0)
  have h_lam_nonzero : h_eval_hom (Λ l₀) ≠ 0 := by
    intro h0
    apply hjl
    have := sl_condition _ h0
    rw [hΛ L h_galois_embedding h_phi_eq_i] at this
    rw [← this]
    have slope_eq_lambda : (Sum.elim (fun t => h_galois_embedding (C (x t))) fun s => h_galois_embedding (X s)) =
        Sum.elim x fun m => algebraMap S.E L (e m) := by
      funext s
      cases s <;> simp [h_galois_embedding]
    rw [slope_eq_lambda]
  have hermitian_diag_result : (exp_bound_exponential_bounds_separability_subfields - dirichlet_finite_generation_span_products).compatibility_condition_extension_data_boundedness fun m => h_eval_hom (Λ m) := by
    have h := S.G.sound M exp_bound_exponential_bounds_separability_subfields dirichlet_finite_generation_span_products _ _ hX hW j l₀ (by rw [← h_even_condition]; exact h_lam_nonzero)
    have e' : (fun m => h_eval_hom (Λ m)) =
        fun m => aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := funext h_even_condition
    rw [e']
    exact h
  obtain ⟨c', hc', hUy⟩ := h_compat_bounded_6.kernel_eq_image_pi_smul hermitian_diag_result
  have neg_log_finite_place : ∀ m, h_eval_hom (Λ m) / h_eval_hom (Λ b) = κ (ζ m / ζ b) := fun m => by
    rw [← hyc, congrFun hUy m, congrFun hUy b]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hc']
  have le_maximal : h_eval_hom Q = 0 := by
    rw [key M h_eval_hom h_algebra_map_comm (matrix_entrywise_differentiable_analytic_growth_bounds_2.restrictScalars S.k) (fun t => by simpa [h_eval_hom] using obtain_third t)
      (fun s => by simpa [h_eval_hom] using h_derivation_lift (w s)) hMb]
    simp only [neg_log_finite_place]
    have h_proportionality : ∀ a, h_eval_hom (C (v a)) = S.ω.gen_element_of_index_schanuel_main_existence a b (fun m => κ (ζ m / ζ b)) (matrix_entrywise_differentiable_analytic_growth_bounds_2.restrictScalars S.k) :=
      fun a => by rw [complex_sign_to_zmod2 a]; simp [h_eval_hom, v]
    simp only [h_proportionality]
    rw [← derivation_ratio_expansion_algebra_map S.homogeneous Φ hb h_transitive d hd κ (matrix_entrywise_differentiable_analytic_growth_bounds_2.restrictScalars S.k) l, sub_self, mul_zero]
  have lattice_eq := sl_condition Q le_maximal
  rw [key L h_galois_embedding h_phi_eq_i (D.restrictScalars S.k) (fun t => by simp [h_galois_embedding]) (fun s => by simp [h_galois_embedding])
    (by rw [hcb]; exact hc)] at lattice_eq
  have hxq : ∀ m, h_galois_embedding (Λ m) / h_galois_embedding (Λ b) = x m := fun m => by
    rw [h_apply_eq_scaled, hcb, mul_div_cancel_left₀ _ hc]
  simp only [hxq] at lattice_eq
  rcases mul_eq_zero.1 lattice_eq with h | h
  · exact absurd ((pow_eq_zero_iff (by omega)).1 h) (by rw [hcb]; exact hc)
  · rw [sub_eq_zero] at h
    simpa [h_galois_embedding, v] using h

end valuation_height_bounds_4.derivation_height_main.implication_chain_ab
