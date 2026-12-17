module
public import Proofs.derivation_aeval_evaluation
public import Proofs.formal_deriv_eval
public import Proofs.single_var_poly_homomorphism
public import Proofs.dual_number_derivatives

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.formal_derivative_evaluation
open MvPolynomial gluing_data_structure_derivation_height_main implication_chain_ab bounded_height_framework.effective_nullstellensatz_projective

private theorem mv_poly_extension_decomposition {E L σ : Type} [Field E] [Field L] [Algebra E L] (Q : MvPolynomial σ L) :
    ∃ (h : ℕ) (l : Fin h → L) (phi_representable : Fin h → MvPolynomial σ E), LinearIndependent E l ∧
      ∀ (A : Type) [CommRing A] [Algebra E A] (f : L →+* A), (∀ a : E, f (algebraMap E L a) = algebraMap E A a) →
        ∀ z : σ → A, eval₂ f z Q = ∑ u, f (l u) * aeval z (phi_representable u) := by
  classical
  let V : Submodule E L := Submodule.span E (Set.range fun α : Q.support => Q.coeff α)
  haveI : Module.Finite E V := FiniteDimensional.span_of_finite E (Set.finite_range _)
  let le_power_sum_bound := Module.finBasis E V
  let l : Fin (Module.finrank E V) → L := fun u => (le_power_sum_bound u : L)
  have hl : LinearIndependent E l := le_power_sum_bound.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hmem : ∀ α ∈ Q.support, Q.coeff α ∈ V := fun α hα => Submodule.subset_span ⟨⟨α, hα⟩, rfl⟩
  let c : (σ →₀ ℕ) → Fin (Module.finrank E V) → E := fun α u =>
    if h : α ∈ Q.support then le_power_sum_bound.repr ⟨Q.coeff α, hmem α h⟩ u else 0
  have h_deg : ∀ α ∈ Q.support, Q.coeff α = ∑ u, c α u • l u := by
    intro α hα
    have := congrArg Subtype.val (le_power_sum_bound.sum_repr ⟨Q.coeff α, hmem α hα⟩)
    rw [Submodule.coe_sum] at this
    simpa only [c, dif_pos hα, Submodule.coe_smul] using this.symm
  refine ⟨_, l, fun u => ∑ α ∈ Q.support, monomial α (c α u), hl, fun A _ _ f hf z => ?_⟩
  conv_lhs => rw [Q.as_sum]
  simp only [eval₂_sum, eval₂_monomial, map_sum, aeval_monomial, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [h_deg α hα, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Algebra.smul_def, map_mul, hf]
  ring

private theorem aeval_vanishes_on_ideal_span {k L σ ι : Type} [CommRing k] [CommRing L] [Algebra k L]
    {ρ : ι → MvPolynomial σ k} {x : σ → L} (h : ∀ i, aeval x (ρ i) = 0) {p : MvPolynomial σ k}
    (hp : p ∈ Ideal.span (Set.range ρ)) : aeval x p = 0 := by
  have hle : Ideal.span (Set.range ρ) ≤ RingHom.ker (aeval x : MvPolynomial σ k →ₐ[k] L) :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  exact RingHom.mem_ker.1 (hle hp)

private theorem iterated_aeval_compose {R A B n m : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] [Algebra A B] [IsScalarTower R A B] (u : n → B) (z : m → A) (P : MvPolynomial (n ⊕ m) R) :
    aeval u (aeval (Sum.elim X fun s => C (z s)) P : MvPolynomial n A) =
      aeval (Sum.elim u fun s => algebraMap A B (z s)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [IsScalarTower.algebraMap_apply R A B]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem pderiv_product_with_variable {A L n : Type} [CommRing A] [CommRing L] [Algebra A L] [Fintype n] [DecidableEq n]
    (p : MvPolynomial n A) (i : n) (u v : n → L) :
    ∑ l, aeval u (pderiv l (p * X i)) * v l = aeval u p * v i + u i * ∑ l, aeval u (pderiv l p) * v l := by
  simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · simp [Pi.single_apply, mul_comm]
  · exact Finset.sum_congr rfl fun l _ => by ring

private theorem eval2_vanishing_transfer (S : number_field_setup) {L K₀ M : Type} [Field L] [Algebra S.E L] [Field K₀]
    [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀] [Field M] [Algebra S.E M]
    (i : L →ₐ[S.E] M) (i' : K₀ →ₐ[S.E] M) {o₁ : Fin (S.r + 1)} {W : S.G.pointed_stalk_hom K₀} {w : Fin (S.r + 1) → K₀}
    (hW : W.compatibility_condition_extension_data_boundedness w) (hwo : w o₁ = 1) (G : MvPolynomial (Fin (S.r + 1)) L)
    (hG : ∀ (P : S.G.pointed_stalk_hom S.E) (z : Fin (S.r + 1) → S.E), P.compatibility_condition_extension_data_boundedness z → z o₁ = 1 →
      eval₂ (RingHom.id L) (fun s => algebraMap S.E L (z s)) G = 0) :
    eval₂ (i : L →+* M) (fun s => i' (w s)) G = 0 := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨h, l, phi_representable, hl, exp_nilpotent_intertiner⟩ := mv_poly_extension_decomposition (E := S.E) G
  rw [exp_nilpotent_intertiner M (i : L →+* M) (fun a => i.commutes a)]
  refine Finset.sum_eq_zero fun u _ => ?_
  have hQ : ∀ (P : S.G.pointed_stalk_hom S.E) (z : Fin (S.r + 1) → S.E), P.compatibility_condition_extension_data_boundedness z → z o₁ = 1 → aeval z (phi_representable u) = 0 := by
    intro P z hP hz
    have h1 := exp_nilpotent_intertiner L (RingHom.id L) (fun _ => rfl) (fun s => algebraMap S.E L (z s))
    rw [hG P z hP hz] at h1
    have h2 : ∑ u, aeval z (phi_representable u) • l u = 0 := by
      rw [h1]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hz := tensor_product_transcendence_degree.aeval_alg_hom_commute (Algebra.ofId S.E L) z (phi_representable u)
      simp only [Algebra.ofId_apply] at hz
      rw [Algebra.smul_def, hz, RingHom.id_apply, mul_comm]
    exact (Fintype.linearIndependent_iff.1 hl) _ h2 u
  obtain ⟨q, hq, h_approx_2⟩ := exists_homogeneous_component_matching_at_coordinate (phi_representable u) o₁ _ le_rfl
  have boolean_component_weight : ∀ p ∈ (Set.univ : Set (S.G.pointed_stalk_hom S.E)), aeval p.1.rep (X o₁ * q) = 0 := by
    intro p _
    by_cases h0 : p.1.rep o₁ = 0
    · simp [h0]
    · have hz : p.compatibility_condition_extension_data_boundedness ((p.1.rep o₁)⁻¹ • p.1.rep) := (pointed_stalk_hom.representative_satisfies_representative_relation p).smul (inv_ne_zero h0)
      have h_cross_block : ((p.1.rep o₁)⁻¹ • p.1.rep) o₁ = 1 := by simp [h0]
      have h1 := hQ p _ hz h_cross_block
      rw [← h_approx_2 S.E _ h_cross_block] at h1
      have h2 : p.1.rep = p.1.rep o₁ • ((p.1.rep o₁)⁻¹ • p.1.rep) := by rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
      rw [map_mul, h2, tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq, h1, mul_zero, mul_zero]
  have h_w_nonneg : aeval W.1.rep (X o₁ * q) = 0 :=
    (number_field_setup.equivalence_iff S W W).2 (fun _ _ _ h => h) _ _ ((isHomogeneous_X _ _).mul hq)
      fun p _ => boolean_component_weight p (Set.mem_univ p)
  obtain ⟨a, ha, hwa⟩ := (pointed_stalk_hom.representative_satisfies_representative_relation W).kernel_eq_image_pi_smul hW
  have hw0 : aeval w (X o₁ * q) = 0 := by
    rw [hwa, tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds ((isHomogeneous_X _ _).mul hq), h_w_nonneg, mul_zero]
  rw [map_mul, aeval_X, hwo, one_mul, h_approx_2 K₀ w hwo] at hw0
  rw [tensor_product_transcendence_degree.aeval_alg_hom_commute i' w, hw0, map_zero, mul_zero]

theorem derivation_sum_vanishing (S : number_field_setup) (hC : divisibility_closure_condition) {K : Type} [Field K] [Algebra S.k K]
    {o : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K} (hgen : S.ω.good_point_condition_good_points_derivations o ζ) {ι : Type}
    {ρ₁ : ι → MvPolynomial (Fin (S.r + 1)) S.k} (h_ih_result_5 : S.homogeneous_ideal_membership_property ρ₁) {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅)
    (c : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k)
    (hc : ∀ D : Derivation S.k K K, ∑ l, aeval (fun j => ζ j / ζ b) (c l) * D (ζ l / ζ b) = 0)
    {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    {x y : Fin (S.r + 1) → L} (hxy : trivial_square_zero_spec ρ₁ x y) (hxb : x b = 1) (hyb : y b = 0) :
    ∑ l, aeval x (c l) * y l = 0 := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have h_aeval_zero_23 : ∀ i, aeval x (S.ρ i) = 0 := by
    intro i
    obtain ⟨e, he⟩ := S.homogeneous i
    obtain ⟨N, hN⟩ := (h_ih_result_5 (S.ρ i) e he).1 (fun P => (pointed_stalk_hom.representative_satisfies_representative_relation P).system_aeval_vanishing S.homogeneous i) b
    have := aeval_vanishes_on_ideal_span (fun j => (hxy.2 j).1) hN
    rwa [map_mul, map_pow, aeval_X, hxb, one_pow, one_mul] at this
  have hx : S.ω.base_point_condition b x := ⟨hb, hxb, h_aeval_zero_23⟩
  obtain ⟨fin_prefix, hxP⟩ : ∃ P : S.G.pointed_stalk_hom L, P.compatibility_condition_extension_data_boundedness x :=
    pointed_stalk_hom.common_zero_gives_projective_point S.homogeneous hx.2.2 ⟨b, hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
  have h_transitive : ζ b ≠ 0 := by
    intro h_transitive
    have h0 := hgen.2.2 L fin_prefix (X b) 1 (isHomogeneous_X _ b) (by simp [h_transitive])
    obtain ⟨u, -, hxu⟩ := (pointed_stalk_hom.representative_satisfies_representative_relation fin_prefix).kernel_eq_image_pi_smul hxP
    have := congrFun hxu b
    rw [aeval_X] at h0
    rw [Pi.smul_apply, smul_eq_mul, h0, mul_zero, hx.2.1] at this
    exact one_ne_zero this
  obtain ⟨K₀, _, _, _, _, Z, -, morphism_evaluation_at_points⟩ := number_field_setup.existence_of_special_extension_derivation_height_main hC S hgen
  obtain ⟨o₁, e, he, h_result_4⟩ : ∃ o₁ e, S.ω.base_point_condition o₁ e ∧ (0 : S.G.pointed_stalk_hom S.E).compatibility_condition_extension_data_boundedness e :=
    pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous _
  have h_z_nonneg : Z.structure_equivalence_under_substitution S.E (0 : S.G.pointed_stalk_hom S.E) := by
    have : (0 : S.G.pointed_stalk_hom S.E) ∈ S.frobenius_twisted_vector Z := by rw [morphism_evaluation_at_points]; trivial
    exact this
  have h_ev_and_height_bound : Z.1.rep o₁ ≠ 0 := h_z_nonneg.ne_zero_of_equiv (pointed_stalk_hom.representative_satisfies_representative_relation Z) h_result_4 (by rw [he.2.1]; exact one_ne_zero)
  obtain ⟨w, h_w_def_2⟩ : ∃ w, w = (Z.1.rep o₁)⁻¹ • Z.1.rep := ⟨_, rfl⟩
  have h_morphism_eval_2 : Z.compatibility_condition_extension_data_boundedness w := h_w_def_2 ▸ (pointed_stalk_hom.representative_satisfies_representative_relation Z).smul (inv_ne_zero h_ev_and_height_bound)
  have hwo : w o₁ = 1 := by simp [h_w_def_2, h_ev_and_height_bound]
  have hwe : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval w q = 0 → aeval e q = 0 :=
    (pointed_stalk_hom.base_change_iff_aeval_vanishing h_morphism_eval_2 h_result_4 hwo he.2.1).1 h_z_nonneg
  obtain ⟨M, _, _, _, _, i₀, i₁, hi⟩ := tensor_product_transcendence_degree.embed_two_extensions_into_common_field S.k S.E K₀ L
  have hswap : Function.Injective (Algebra.TensorProduct.productMap i₁ i₀) := by
    have e' : Algebra.TensorProduct.productMap i₁ i₀ =
        (Algebra.TensorProduct.productMap i₀ i₁).comp (Algebra.TensorProduct.comm S.E L K₀).toAlgHom :=
      Algebra.TensorProduct.ext' fun a c => by simp [mul_comm]
    rw [e']
    exact hi.comp (Algebra.TensorProduct.comm S.E L K₀).injective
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
  obtain ⟨v, v_def_2⟩ : ∃ v, v = ((exp_bound_exponential_bounds_separability_subfields - dirichlet_finite_generation_span_products).1.rep o)⁻¹ • (exp_bound_exponential_bounds_separability_subfields - dirichlet_finite_generation_span_products).1.rep := ⟨_, rfl⟩
  have h_aeval_eq_y : (exp_bound_exponential_bounds_separability_subfields - dirichlet_finite_generation_span_products).compatibility_condition_extension_data_boundedness v := v_def_2 ▸ (pointed_stalk_hom.representative_satisfies_representative_relation _).smul (inv_ne_zero y_in_orbit)
  have hvo : v o = 1 := by simp [v_def_2, y_in_orbit]
  have h2 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval v q = 0 → aeval ζ q = 0 := by
    intro q hq
    have h := (pointed_stalk_hom.base_change_iff_aeval_vanishing h_aeval_eq_y finite_reindex_prop hvo h_base_point_5.2.1).1 h_struct_equiv (MvPolynomial.map (algebraMap S.k S.E) q)
      (by rw [aeval_map_algebraMap]; exact hq)
    rw [aeval_map_algebraMap, mv_poly_property] at h
    exact (map_eq_zero_iff _ (algebraMap K alg_closure).injective).1 h
  have h1 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval ζ q = 0 → aeval v q = 0 := by
    intro q hq
    obtain ⟨q', hq', homogeneous_form_eval_diophantine_approximation_main_2⟩ := exists_homogeneous_component_matching_at_coordinate q o _ le_rfl
    have h0 : aeval ζ q' = 0 := by rw [homogeneous_form_eval_diophantine_approximation_main_2 K ζ hgen.1.2.1, hq]
    have h3 := hgen.2.2 M (exp_bound_exponential_bounds_separability_subfields - dirichlet_finite_generation_span_products) q' _ hq' h0
    rw [← homogeneous_form_eval_diophantine_approximation_main_2 M v hvo, v_def_2, tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq', h3, mul_zero]
  obtain ⟨κ, hκ⟩ := field_iso_from_adjoin ζ hgen.2.1 v h1 h2
  have hvb : v b ≠ 0 := by
    rw [← hκ b]
    exact (map_ne_zero κ).2 h_transitive
  have hvc : ∀ m, v m / v b = κ (ζ m / ζ b) := fun m => by rw [map_div₀, hκ, hκ]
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
  obtain ⟨u₀, h_u0_le_u, h_tendsto_sum⟩ := hxP.kernel_eq_image_pi_smul hu
  let Λ : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m)
  let J : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    ∑ t, C (y t) * aeval (Sum.elim (fun t => C (x t)) X) (pderiv (Sum.inl t) (S.G.law j m))
  have h_sum_elim_eq_2 : ∀ (A : Type) [CommRing A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (fun s => φ (Sum.elim (fun t => C (x t)) X s)) = Sum.elim (fun t => φ (C (x t))) fun s => φ (X s) :=
    fun A _ φ => funext fun s => by cases s <;> rfl
  have hΛ : ∀ (A : Type) [CommRing A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ m,
        φ (Λ m) = aeval (Sum.elim (fun t => φ (C (x t))) fun s => φ (X s)) (S.G.law j m) := by
    intro A _ _ φ hφ m
    rw [show Λ m = aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m) from rfl, ring_hom_commutes_with_aeval_derivation_aeval_identities φ hφ, h_sum_elim_eq_2]
  have left_kernel_of_one_minus_eps : ∀ (A : Type) [CommRing A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ m,
        φ (J m) = ∑ t, φ (C (y t)) *
          aeval (Sum.elim (fun t => φ (C (x t))) fun s => φ (X s)) (pderiv (Sum.inl t) (S.G.law j m)) := by
    intro A _ _ φ hφ m
    simp only [J, map_sum, map_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [ring_hom_commutes_with_aeval_derivation_aeval_identities φ hφ, h_sum_elim_eq_2]
  let N := Finset.univ.sup fun l => (c l).totalDegree
  choose ch hch using fun l => exists_homogeneous_component_matching_at_coordinate (c l) b N
    (Finset.le_sup (f := fun l => (c l).totalDegree) (Finset.mem_univ l))
  let Q : MvPolynomial (Fin (S.r + 1)) L := ∑ l, aeval Λ (ch l) * (J l * Λ b - Λ l * J b)
  let h_eval_hom : MvPolynomial (Fin (S.r + 1)) L →+* M := eval₂Hom (i₁ : L →+* M) fun s => i₀ (w s)
  let h_galois_embedding : MvPolynomial (Fin (S.r + 1)) L →+* L := eval₂Hom (RingHom.id L) fun s => algebraMap S.E L (e s)
  have h_algebra_map_comm : ∀ c : S.k, h_eval_hom (C (algebraMap S.k L c)) = algebraMap S.k M c := fun c => by
    simp [h_eval_hom, IsScalarTower.algebraMap_apply S.k S.E L, IsScalarTower.algebraMap_apply S.k S.E M]
  have h_phi_eq_i : ∀ c : S.k, h_galois_embedding (C (algebraMap S.k L c)) = algebraMap S.k L c := fun c => by simp [h_galois_embedding]
  have sl_condition : ∀ P : MvPolynomial (Fin (S.r + 1)) L, h_eval_hom P = 0 → h_galois_embedding P = 0 := fun P hP =>
    zero_transfer_across_embeddings i₁ i₀ hi w e hwe P hP
  have slope_eq_lambda : (Sum.elim (fun t => h_galois_embedding (C (x t))) fun s => h_galois_embedding (X s)) =
      Sum.elim x fun m => algebraMap S.E L (e m) := by
    funext s
    cases s <;> simp [h_galois_embedding]
  have h_apply_eq_scaled : ∀ m, h_galois_embedding (Λ m) = u₀ * x m := by
    intro m
    rw [hΛ L h_galois_embedding h_phi_eq_i, slope_eq_lambda]
    have := congrFun h_tendsto_sum m
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact this
  have hcb : h_galois_embedding (Λ b) = u₀ := by rw [h_apply_eq_scaled, hx.2.1, mul_one]
  have h_even_condition : ∀ m, h_eval_hom (Λ m) = aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := by
    intro m
    rw [hΛ M h_eval_hom h_algebra_map_comm]
    have h_eval_split_2 : (Sum.elim (fun t => h_eval_hom (C (x t))) fun s => h_eval_hom (X s)) =
        Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s) := by
      funext s
      cases s <;> simp [h_eval_hom]
    rw [h_eval_split_2]
  have hMb : h_eval_hom (Λ b) ≠ 0 := fun h0 => h_u0_le_u (hcb ▸ sl_condition _ h0)
  have h_lam_nonzero : h_eval_hom (Λ l₀) ≠ 0 := by
    intro h0
    apply hjl
    have := sl_condition _ h0
    rw [hΛ L h_galois_embedding h_phi_eq_i, slope_eq_lambda] at this
    exact this
  have hermitian_diag_result : (exp_bound_exponential_bounds_separability_subfields - dirichlet_finite_generation_span_products).compatibility_condition_extension_data_boundedness fun m => h_eval_hom (Λ m) := by
    have h := S.G.sound M exp_bound_exponential_bounds_separability_subfields dirichlet_finite_generation_span_products _ _ hX hW j l₀ (by rw [← h_even_condition]; exact h_lam_nonzero)
    have e' : (fun m => h_eval_hom (Λ m)) =
        fun m => aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := funext h_even_condition
    rw [e']
    exact h
  obtain ⟨u₁, hu₁, hu_prop⟩ := h_aeval_eq_y.kernel_eq_image_pi_smul hermitian_diag_result
  have neg_log_finite_place : ∀ m, h_eval_hom (Λ m) / h_eval_hom (Λ b) = κ (ζ m / ζ b) := fun m => by
    rw [← hvc, congrFun hu_prop m, congrFun hu_prop b]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hu₁]
  set U : Fin (S.r + 1) → M := fun m => κ (ζ m / ζ b) with submatrix_def
  have b_in_k0 : U b = 1 := by
    show κ (ζ b / ζ b) = 1
    rw [div_self h_transitive, map_one]
  have h_lambda_ratio : ∀ m, h_eval_hom (Λ m) = h_eval_hom (Λ b) * U m := fun m => by
    rw [show U m = κ (ζ m / ζ b) from rfl, ← neg_log_finite_place m, mul_div_cancel₀ _ hMb]
  set tau_membership_condition : Fin (S.r + 1) → M := fun m => h_eval_hom (J m) - U m * h_eval_hom (J b) with tau_def
  have tau_eq_zero : tau_membership_condition b = 0 := by simp [tau_def, b_in_k0]
  have hξ : IntermediateField.adjoin S.k (Set.range fun m => ζ m / ζ b) = ⊤ := by
    apply top_le_iff.1
    rw [← hgen.2.1]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨m, rfl⟩
    have e1 : ζ m = (ζ m / ζ b) / (ζ o / ζ b) := by rw [hgen.1.2.1]; field_simp
    rw [e1]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩)
  have hY : ∀ f : MvPolynomial (Fin (S.r + 1)) S.k, aeval (fun m => ζ m / ζ b) f = 0 →
      ∑ l, aeval U (pderiv l f) * tau_membership_condition l = 0 := by
    intro f hf
    obtain ⟨paired_weight_bracket_h_e_op_o, hfh, hfe⟩ := exists_homogeneous_component_matching_at_coordinate f b f.totalDegree le_rfl
    have h_zeta_decomp : ζ = ζ b • fun m => ζ m / ζ b := funext fun m => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_div_cancel₀ _ h_transitive]
    have aeval_ratio_eq : aeval ζ paired_weight_bracket_h_e_op_o = 0 := by
      rw [h_zeta_decomp, tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hfh, hfe K (fun m => ζ m / ζ b) (div_self h_transitive), hf,
        mul_zero]
    have h_compat_forall : ∀ (F : Type) [Field F] [Algebra S.k F] (P : S.G.pointed_stalk_hom F) (z : Fin (S.r + 1) → F), P.compatibility_condition_extension_data_boundedness z →
        aeval z paired_weight_bracket_h_e_op_o = 0 := by
      intro F _ _ P z hz
      have h0 := hgen.2.2 F P paired_weight_bracket_h_e_op_o _ hfh aeval_ratio_eq
      obtain ⟨a, -, hza⟩ := (pointed_stalk_hom.representative_satisfies_representative_relation P).kernel_eq_image_pi_smul hz
      rw [hza, tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hfh, h0, mul_zero]
    have hcc : constantCoeff paired_weight_bracket_h_e_op_o = 0 := by
      have h0 : aeval ((0 : K) • ζ) paired_weight_bracket_h_e_op_o = 0 := by
        rw [tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hfh, aeval_ratio_eq, mul_zero]
      rw [zero_smul, aeval_zero] at h0
      exact (map_eq_zero_iff _ (algebraMap S.k K).injective).1 h0
    have rational_in_zmultiples_implies_zero : ∀ (F : Type) [Field F] [Algebra S.k F], aeval (0 : Fin (S.r + 1) → F) paired_weight_bracket_h_e_op_o = 0 := fun F _ _ => by
      rw [aeval_zero, hcc, map_zero]
    let G : MvPolynomial (Fin (S.r + 1)) L := ∑ m, aeval Λ (pderiv m paired_weight_bracket_h_e_op_o) * J m
    have h_compat_bounded_5 : ∀ (P' : S.G.pointed_stalk_hom S.E) (z' : Fin (S.r + 1) → S.E), P'.compatibility_condition_extension_data_boundedness z' → z' o₁ = 1 →
        eval₂ (RingHom.id L) (fun s => algebraMap S.E L (z' s)) G = 0 := by
      intro P' z' hP' _
      let eval_hom : MvPolynomial (Fin (S.r + 1)) L →+* L := eval₂Hom (RingHom.id L) fun s => algebraMap S.E L (z' s)
      have h_phi_prop_3 : ∀ c : S.k, eval_hom (C (algebraMap S.k L c)) = algebraMap S.k L c := fun c => by simp [eval_hom]
      have h_sum_elim_eq : (Sum.elim (fun t => eval_hom (C (x t))) fun s => eval_hom (X s)) =
          Sum.elim x fun s => algebraMap S.E L (z' s) := by
        funext s
        cases s <;> simp [eval_hom]
      let mv_poly_map : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun m =>
        aeval (Sum.elim X fun s => C (z' s)) (S.G.law j m)
      have h_normalized_ratio : ∀ (P : S.G.pointed_stalk_hom S.E) (z : Fin (S.r + 1) → S.E), P.compatibility_condition_extension_data_boundedness z → z b = 1 → aeval z (aeval mv_poly_map paired_weight_bracket_h_e_op_o) = 0 := by
        intro P z hP _
        have hc' := tensor_product_transcendence_degree.aeval_alg_hom_commute ((aeval z).restrictScalars S.k) mv_poly_map paired_weight_bracket_h_e_op_o
        simp only [AlgHom.restrictScalars_apply] at hc'
        rw [← hc']
        have h_det_eq : ∀ m, aeval z (mv_poly_map m) = aeval (Sum.elim z z') (S.G.law j m) := fun m => by
          simp only [mv_poly_map, iterated_aeval_compose z z', Algebra.algebraMap_self_apply]
        simp only [h_det_eq]
        by_cases kernel_nonzero : ∃ m, aeval (Sum.elim z z') (S.G.law j m) ≠ 0
        · obtain ⟨m, hm⟩ := kernel_nonzero
          exact h_compat_forall S.E (P - P') _ (S.G.sound S.E P P' z z' hP hP' j m hm)
        · push_neg at kernel_nonzero
          rw [show (fun m => aeval (Sum.elim z z') (S.G.law j m)) = 0 from funext kernel_nonzero]
          exact rational_in_zmultiples_implies_zero S.E
      have hD := directional_derivative_vanishes_on_ideal_formal_derivative_evaluation S h_ih_result_5 hxy hxb hyb _ h_normalized_ratio
      rw [chain_rule_directional_derivative paired_weight_bracket_h_e_op_o mv_poly_map x y] at hD
      refine Eq.trans ?_ hD
      show eval_hom G = _
      simp only [G, map_sum, map_mul, ring_hom_commutes_with_aeval_derivation_aeval_identities eval_hom h_phi_prop_3, hΛ L eval_hom h_phi_prop_3, left_kernel_of_one_minus_eps L eval_hom h_phi_prop_3, h_sum_elim_eq]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      · simp only [mv_poly_map, iterated_aeval_compose]
      · refine Finset.sum_congr rfl fun t _ => ?_
        simp only [mv_poly_map, pderiv_commutes_with_partial_aeval, iterated_aeval_compose]
        rw [mul_comm]
        simp [eval_hom]
    have h_comap_aeval : h_eval_hom G = 0 := eval2_vanishing_transfer S i₁ i₀ h_morphism_eval_2 hwo G h_compat_bounded_5
    simp only [G, map_sum, map_mul, ring_hom_commutes_with_aeval_derivation_aeval_identities h_eval_hom h_algebra_map_comm] at h_comap_aeval
    have hpd : ∀ m, aeval (fun i => h_eval_hom (Λ i)) (pderiv m paired_weight_bracket_h_e_op_o) =
        h_eval_hom (Λ b) ^ (f.totalDegree - 1) * aeval U (pderiv m paired_weight_bracket_h_e_op_o) := fun m => by
      rw [show (fun i => h_eval_hom (Λ i)) = h_eval_hom (Λ b) • U from funext fun i => by rw [h_lambda_ratio]; rfl,
        tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (hfh.pderiv (i := m))]
    simp only [hpd, mul_assoc] at h_comap_aeval
    rw [← Finset.mul_sum] at h_comap_aeval
    have hG' : ∑ m, aeval U (pderiv m paired_weight_bracket_h_e_op_o) * h_eval_hom (J m) = 0 :=
      (mul_eq_zero.1 h_comap_aeval).resolve_left (pow_ne_zero _ hMb)
    have hfU : aeval U f = 0 := by
      rw [submatrix_def, tensor_product_transcendence_degree.aeval_alg_hom_commute κ (fun m => ζ m / ζ b) f, hf, map_zero]
    have trunc_error_bound_2 : ∑ m, U m * aeval U (pderiv m paired_weight_bracket_h_e_op_o) = 0 := by
      have := congrArg (aeval U) hfh.sum_X_mul_pderiv
      simp only [map_sum, map_mul, aeval_X, map_nsmul] at this
      rw [this, hfe M U b_in_k0, hfU, smul_zero]
    rw [derivative_sum_invariant_under_agreement f paired_weight_bracket_h_e_op_o b (fun A _ _ z hz => (hfe A z hz).symm) U tau_membership_condition b_in_k0 tau_eq_zero]
    simp only [tau_def, mul_sub, Finset.sum_sub_distrib]
    rw [hG']
    have eval_rename_sum_inr_eq_aeval_map : ∑ m, aeval U (pderiv m paired_weight_bracket_h_e_op_o) * (U m * h_eval_hom (J b)) = h_eval_hom (J b) * ∑ m, U m * aeval U (pderiv m paired_weight_bracket_h_e_op_o) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [eval_rename_sum_inr_eq_aeval_map, trunc_error_bound_2, mul_zero, sub_zero]
  have le_maximal : h_eval_hom Q = 0 := by
    have h_deriv_map_zero := derivation_extension_principle hξ κ c hc tau_membership_condition hY
    simp only [Q, map_sum, map_mul, map_sub, ring_hom_commutes_with_aeval_derivation_aeval_identities h_eval_hom h_algebra_map_comm]
    have e1 : ∀ l, aeval (fun m => h_eval_hom (Λ m)) (ch l) = h_eval_hom (Λ b) ^ N * aeval U (c l) := fun l => by
      rw [show (fun m => h_eval_hom (Λ m)) = h_eval_hom (Λ b) • U from funext fun m => by rw [h_lambda_ratio]; rfl,
        tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (hch l).1, (hch l).2 M U b_in_k0]
    simp only [e1]
    rw [show (∑ l, h_eval_hom (Λ b) ^ N * aeval U (c l) * (h_eval_hom (J l) * h_eval_hom (Λ b) - h_eval_hom (Λ l) * h_eval_hom (J b))) =
        h_eval_hom (Λ b) ^ (N + 1) * ∑ l, aeval U (c l) * tau_membership_condition l by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [h_lambda_ratio l]
      simp only [tau_def]
      ring, h_deriv_map_zero, mul_zero]
  have exists_orthogonal_nilpotent_element : ∀ m, h_galois_embedding (J m) - x m * h_galois_embedding (J b) = u₀ * y m := by
    intro m
    let A : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l =>
      aeval (Sum.elim X fun s => C (e s)) (S.G.law j l)
    have boolean_component_weight : ∀ (P : S.G.pointed_stalk_hom S.E) (z : Fin (S.r + 1) → S.E), P.compatibility_condition_extension_data_boundedness z → z b = 1 →
        aeval z (A m * X b - A b * X m) = 0 := by
      intro P z hP _
      have h_det_eq : ∀ l, aeval z (A l) = aeval (Sum.elim z e) (S.G.law j l) := fun l => by
        simp only [A, iterated_aeval_compose z e, Algebra.algebraMap_self_apply]
      simp only [map_sub, map_mul, aeval_X, h_det_eq]
      by_cases kernel_nonzero : ∃ l, aeval (Sum.elim z e) (S.G.law j l) ≠ 0
      · obtain ⟨l, hl⟩ := kernel_nonzero
        have h := S.G.sound S.E P (0 : S.G.pointed_stalk_hom S.E) z e hP h_result_4 j l hl
        have h' : (P - 0).compatibility_condition_extension_data_boundedness _ := h
        rw [sub_zero] at h'
        obtain ⟨a, -, hza⟩ := hP.kernel_eq_image_pi_smul h'
        have obtain_decomp := congrFun hza m
        have hzb := congrFun hza b
        simp only [Pi.smul_apply, smul_eq_mul] at obtain_decomp hzb
        rw [obtain_decomp, hzb]
        ring
      · push_neg at kernel_nonzero
        rw [kernel_nonzero m, kernel_nonzero b]
        ring
    have hD := directional_derivative_vanishes_on_ideal_formal_derivative_evaluation S h_ih_result_5 hxy hxb hyb _ boolean_component_weight
    have hDA : ∀ l, ∑ t, aeval x (pderiv t (A l)) * y t = h_galois_embedding (J l) := by
      intro l
      rw [left_kernel_of_one_minus_eps L h_galois_embedding h_phi_eq_i, slope_eq_lambda]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [A, pderiv_commutes_with_partial_aeval, iterated_aeval_compose]
      rw [mul_comm]
      simp [h_galois_embedding]
    have hAx : ∀ l, aeval x (A l) = u₀ * x l := fun l => by
      have hl := congrFun h_tendsto_sum l
      simp only [Pi.smul_apply, smul_eq_mul] at hl
      simp only [A, iterated_aeval_compose]
      exact hl
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, pderiv_product_with_variable, hDA, hAx, hxb, hyb] at hD
    linear_combination hD
  have lattice_eq := sl_condition Q le_maximal
  simp only [Q, map_sum, map_mul, map_sub, ring_hom_commutes_with_aeval_derivation_aeval_identities h_galois_embedding h_phi_eq_i, h_apply_eq_scaled] at lattice_eq
  have e2 : ∀ l, aeval (fun t => u₀ * x t) (ch l) = u₀ ^ N * aeval x (c l) := fun l => by
    rw [show (fun t => u₀ * x t) = u₀ • x from rfl, tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (hch l).1,
      (hch l).2 L x hxb]
  simp only [e2, hxb, mul_one] at lattice_eq
  rw [show (∑ l, u₀ ^ N * aeval x (c l) * (h_galois_embedding (J l) * u₀ - u₀ * x l * h_galois_embedding (J b))) =
      u₀ ^ (N + 2) * ∑ l, aeval x (c l) * y l by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := exists_orthogonal_nilpotent_element l
    linear_combination (u₀ ^ (N + 1) * aeval x (c l)) * this] at lattice_eq
  exact (mul_eq_zero.1 lattice_eq).resolve_left (pow_ne_zero _ h_u0_le_u)

end valuation_height_bounds_4.derivation_height_main.formal_derivative_evaluation
