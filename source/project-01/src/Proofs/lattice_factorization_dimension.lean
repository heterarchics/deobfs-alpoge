import Proofs.exponential_map_surjectivity
import Proofs.shafarevich_conjecture
import Proofs.kernel_lattice_approximation
import Proofs.auxiliary_factorization_galois
import Proofs.scheme_morphism_identity

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K galois_stabilizer_spec CategoryTheory
open private tensor_lift_to_omega from Proofs.scheme_morphism_identity

variable {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g k N m : ℕ}

section
variable {c δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ} {T : V (Fin c) →ₗ[ℝ] V (Fin g)}

open Matrix in
private theorem integral_lattice_embedding.phi_component_injective (h : integral_lattice_embedding Ω Ω' T) : Function.Injective T := by
  refine (injective_iff_map_eq_zero _).2 fun a e => ?_
  have e' := h.form a (-a.2, a.1)
  rw [e] at e'
  simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add, sub_zero] at e'
  have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))

private theorem abelian_variety_structure_matrix_quadratic_forms.existence_of_factorization_matrix_quadratic_forms {σ : K →+* ℂ} (X : abelian_variety_structure_matrix_quadratic_forms A σ g k N m) (N₀ : N ≠ 0)
    (hN : Even N) (h : integral_lattice_embedding X.Ω Ω' T) (δ₀ : δ ≠ 0) (exponent : ∀ l, δ • lattice_span l ∈ kernel_lattice_def T) :
    ∃ f Λ, theta_structure_matrix_quadratic_forms f Λ ∧ (∀ a, affine_transform Ω' a ∈ Λ ↔ X.exp_linear_map (T a) = 0) ∧
      ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (X.form · (T a)) = κ • f (affine_transform Ω' a) := by
  obtain ⟨f, Λ, E, mem, value⟩ := X.lattice_form_decomposition N₀ hN
  obtain ⟨P, hP⟩ := X.symm_implies.lift_equiv_from_images
  obtain ⟨Q, hQ⟩ := h.symm_implies.lift_equiv_from_images
  obtain ⟨M, hM⟩ := h.linear
  let B : (Fin c → ℂ) →L[ℂ] (Fin g → ℂ) := M.mulVecLin.toContinuousLinearMap
  have hB (a) : B (affine_transform Ω' a) = affine_transform X.Ω (T a) := (hM a).symm
  have mem' (a) : B (affine_transform Ω' a) ∈ Λ ↔ X.exp_linear_map (T a) = 0 := hB a ▸ mem _
  refine ⟨f ∘ B, Λ.comap B.toLinearMap.toAddMonoidHom,
    ⟨E.differentiable.comp B.differentiable, fun z => E.ne_zero _, fun z t κ q => ?_, fun z w => ?_,
      Q '' Metric.closedBall 0 (k * δ), (isCompact_closedBall _ _).image Q.continuous, fun z => ?_⟩, mem',
    fun a => by simpa only [Function.comp_apply, hB] using value (T a)⟩
  · rw [fderiv_comp z (E.differentiable _) B.differentiableAt, B.fderiv] at q
    obtain ⟨a, rfl⟩ := Q.surjective t
    have e : B (Q a) = 0 := E.fderiv_condition _ _ _ q
    rw [hQ, hB, ← hP, P.map_eq_zero_iff, map_eq_zero_iff _ h.phi_component_injective] at e
    rw [e, map_zero]
  · exact (E.fibre _ _).trans (by rw [← map_sub]; rfl)
  · obtain ⟨a, rfl⟩ := Q.surjective z
    have p : (0 : ℝ) < k * δ := by have := X.ne_zero; positivity
    obtain ⟨a, rfl⟩ : ∃ a', ((k : ℝ) * δ) • a' = a := ⟨_, smul_inv_smul₀ p.ne' a⟩
    refine ⟨Q (((k : ℝ) * δ) • (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i))), ⟨_, ?_, rfl⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.le]
      refine mul_le_of_le_one_right p.le (norm_prod_le_iff.2 ⟨?_, ?_⟩) <;>
        exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (Int.abs_fract.trans_lt (Int.fract_lt_one _)).le
    · obtain ⟨l, hl⟩ := mem_kernel_lattice_iff_exists_lie_lattice_element.1 (exponent (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋))
      have e : a - (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)) =
          lattice_span (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋) := by ext <;> simp [lattice_span]
      rw [← map_sub, ← smul_sub, e, hQ]
      refine (mem' _).2 ?_
      rw [mul_smul, map_smul, Nat.cast_smul_eq_nsmul ℝ δ, hl, X.exp_map_kills_scaled_vector]

end

private theorem abelian_variety_structure_matrix_quadratic_forms.bounded_point_existence (X : abelian_variety_structure_matrix_quadratic_forms A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) g k N m) {y : Fin m → algebraic_closure_Q_galois_stabilizer_arithmetic} {x}
    (h : residue_pair_def e y (X.form · x)) : ∃ P : main_structure_unitary_approximation_setup A, X.lift_coefficient_tuple.lifts_to P.additive_spec_hom_left_component y := by
  obtain ⟨u, u₀, q⟩ := h
  let c := X.lift_coefficient_tuple
  let d : vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  exact (vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.subset_lemma d (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) e (P := (X.exp_linear_map x).hom) ((vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.smul d (X.variable_inclusion_map_substitution_polynomial_construction x)).2
    ⟨Units.mk0 u⁻¹ (inv_ne_zero u₀), (eq_inv_smul_iff₀ u₀).2 q.symm⟩)).imp fun _ => And.left

theorem abelian_variety_structure_matrix_quadratic_forms.dimension_drop_under_linear_map [NumberField K] (X : abelian_variety_structure_matrix_quadratic_forms A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) g k N m)
    (N₀ : N ≠ 0) (hN : Even N) {p : V (Fin g) →ₗ[ℝ] V (Fin g)} {δ : ℕ} (hp : spectral_projection_structure X.Ω p) (ne : p ≠ LinearMap.id)
    (δ₀ : δ ≠ 0) (bounded_degree_polynomial_representation_height_integrality_etal : ∀ l, ∃ l', δ • p (lattice_span l) = lattice_span l')
    (E_element_sum_zero : ∀ (τ : RingAut ℂ) h x, ∃ x', valuation_ring_structure.map A (τ : ℂ →+* ℂ) h (X.exp_linear_map (p x)) = X.exp_linear_map (p x')) :
    ∃ (B : proper_integral_group_object_galois_stabilizer_arithmetic K) (φ : main_structure_unitary_approximation_setup B →+ main_structure_unitary_approximation_setup A), injective_compatible_morphism φ ∧ dim B < g ∧
      ∀ (Q : main_structure_unitary_approximation_setup A) x, valuation_ring_structure.map A e rfl Q = X.exp_linear_map (p x) → Q ∈ φ.range := by
  obtain ⟨c, le, Ω', T, hT, range⟩ := hp.range_preserving_embedding X.symm_implies δ₀ bounded_degree_polynomial_representation_height_integrality_etal
  have lt : c < g := le.lt_of_ne fun q => by
    subst q
    refine ne (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ : x ∈ LinearMap.range p := range ▸ LinearMap.injective_iff_surjective.1 hT.phi_component_injective x
    exact hp.idempotent y
  obtain ⟨f, Λ, embeds, mem, value⟩ := X.existence_of_factorization_matrix_quadratic_forms N₀ hN hT δ₀ (hT.scaling_and_range_property hp δ₀ bounded_degree_polynomial_representation_height_integrality_etal range).1
  obtain ⟨W, hW⟩ := hT.symm_implies.lift_equiv_from_images
  rw [← hW] at mem value
  have rep {y : Fin m → algebraic_closure_Q_galois_stabilizer_arithmetic} (a) : residue_pair_def e y (X.form · (T a)) ↔ residue_pair_def e y (f (W a)) := by
    obtain ⟨κ, infinite_place_coefficient_data, q⟩ := value a
    exact ⟨fun ⟨u, u₀, r⟩ => ⟨κ⁻¹ * u, by positivity, by rw [mul_smul, ← r, q, inv_smul_smul₀ infinite_place_coefficient_data]⟩,
      fun ⟨u, u₀, r⟩ => ⟨κ * u, by positivity, by rw [mul_smul, ← r, q]⟩⟩
  have point (P : main_structure_unitary_approximation_setup A) (a) (h : valuation_ring_structure.map A e rfl P = X.exp_linear_map (T a)) : ∃ y, residue_pair_def e y (f (W a)) :=
    (X.projective_module_dual_section P).imp fun y k => (rep a).1 ((X.map_eq_exp_iff_form_relation e rfl k _).1 h)
  have conj {τ : RingAut ℂ} {h} {a a'} (q : valuation_ring_structure.map A (τ : ℂ →+* ℂ) h (X.exp_linear_map (T a)) = X.exp_linear_map (T a')) :
      ∃ t : ℂ, τ ∘ f (W a) = t • f (W a') := by
    obtain ⟨u, u₀, r⟩ := (X.map_eq_exp_iff_form_relation _ h (P := X.exp_linear_map (T a)) (X.variable_inclusion_map_substitution_polynomial_construction (T a)) _).1 q
    obtain ⟨κ, infinite_place_coefficient_data, s⟩ := value a
    obtain ⟨κ', -, s'⟩ := value a'
    have := (map_ne_zero τ).2 infinite_place_coefficient_data
    refine ⟨κ' / (u * τ κ), funext fun i => ?_⟩
    have := congrFun (s'.symm.trans (r.trans (congrArg (u • τ ∘ ·) s))) i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul] at this ⊢
    rw [div_mul_eq_mul_div, this]
    field_simp
  obtain ⟨B, F, ch, S, ker, holds_commutation_under_algebra_map, coord, -⟩ := auxiliary_function_factorization_matrix_quadratic_forms_2 K (e := e) embeds (fun n z n₀ q => by
      obtain ⟨a, rfl⟩ := W.surjective z
      rw [← map_nsmul, mem, map_nsmul, map_nsmul] at q
      obtain ⟨P, hP⟩ := axiom_bundle.torsion_element_lifts_kz_exponential_property (A := lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) (axiom_bundle.conclusion_implies_final vanishing_ideal_cone_geometry.summand_weight) rfl n₀ q
      exact point P a hP) fun σ => by
    have h : (σ.1 : ℂ →+* ℂ).comp (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) = e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) :=
      RingHom.ext fun z => σ.2 _ ⟨z, z.2, rfl⟩
    refine ⟨map_zero W ▸ conj (h := h) (by simp only [map_zero]), fun z => ?_⟩
    obtain ⟨a, rfl⟩ := W.surjective z
    obtain ⟨x, hx⟩ : T a ∈ LinearMap.range p := range ▸ ⟨a, rfl⟩
    obtain ⟨x', q⟩ := E_element_sum_zero σ.1 h x
    obtain ⟨a', ha'⟩ : p x' ∈ LinearMap.range T := range ▸ ⟨x', rfl⟩
    exact ⟨W a', conj (hx ▸ ha' ▸ q)⟩
  have inj (C : proper_integral_group_object_galois_stabilizer_arithmetic K) : Function.Injective (valuation_ring_structure.map C (i := algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) e rfl) :=
    axiom_bundle.map_injective_for_fields (lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector C) e rfl
  have param (R : main_structure_unitary_approximation_setup B) : ∃ a, valuation_ring_structure.map B e rfl R = F.exp (S (W a)) :=
    ((F.schematization_data_2.surj.comp (S.surjective.comp W.surjective)) _).imp fun _ => Eq.symm
  obtain ⟨u, hu⟩ := tensor_lift_to_omega ch X.lift_coefficient_tuple fun y R k => (param R).elim fun a ha =>
    X.bounded_point_existence ((rep a).2 ((coord R y _ ha).1 k))
  let φ (R : main_structure_unitary_approximation_setup B) : main_structure_unitary_approximation_setup A := Additive.ofMul (R.hom ≫ u)
  have key {R : main_structure_unitary_approximation_setup B} {a} (h : valuation_ring_structure.map B e rfl R = F.exp (S (W a))) : valuation_ring_structure.map A e rfl (φ R) = X.exp_linear_map (T a) := by
    obtain ⟨y, k⟩ : ∃ y, ch.lifts_to R.additive_spec_hom_left_component y :=
      vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.local_ring_point_factorization_exists ⟨ch.1, ch.2, ch.3, ch.4, ch.5, ch.6, ch.7, ch.8⟩ R.additive_spec_hom_left_component
    have r := (rep a).2 ((coord R y _ h).1 k)
    obtain ⟨P, k'⟩ := X.bounded_point_existence r
    rw [show φ R = P from hu y R P k k']
    exact (X.map_eq_exp_iff_form_relation e rfl k' _).2 r
  refine ⟨B, .mk' φ fun R R' => inj A ?_, ⟨(injective_iff_map_eq_zero _).2 fun R q => inj B ?_, u, fun _ => rfl⟩,
    F.dim_eq ▸ lt, fun P x h => ?_⟩
  · obtain ⟨a, ha⟩ := param R
    obtain ⟨a', ha'⟩ := param R'
    rw [map_add, key ha, key ha', key (a := a + a') (by simp only [map_add, ha, ha']), map_add, map_add]
  · obtain ⟨a, ha⟩ := param R
    rw [ha, map_zero, ker, mem, ← key ha]
    exact (congrArg _ q).trans (map_zero _)
  · obtain ⟨a, ha⟩ : p x ∈ LinearMap.range T := range ▸ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := point P a (ha ▸ h)
    obtain ⟨R, hR⟩ := holds_commutation_under_algebra_map y _ hy
    exact ⟨R, inj A ((key hR).trans (ha ▸ h.symm))⟩

end matrix_quadratic_forms_2
