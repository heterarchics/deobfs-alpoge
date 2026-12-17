import Proofs.matrix_eval_composition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace.P
open Matrix Finset Complex Filter Topology almost_complex_lattice_automorphic.L
open galois_descent_framework (matrix_inverse_data)
open matrix_degree_bounded (le_pow_base_bound CoefficientData)
open arithmetic_galois_representation_data (algebraic_closure_Q_in_C structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data)
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : matrix_inverse_data D} {μ : main_structure_frame_derivation_lift K} {n N : ℕ} {c c' : derivation_basis_structure μ n} {A A' F : Type} [CommRing A] [CommRing A'] [CommRing F]
  {P : subspace_data_structure A N n} {P' : subspace_data_structure A' N n} {𝓔 term_eqemvi : Matrix (Fin N) (Fin D.n) μ.M}

theorem real_pullback_compatibility {φ : A →+* μ.M} (re : Real c P φ 𝓔) {α : sq_matrix D.n ℚ} (h : D.Hom D α) (u : IsUnit (le_pow_base_bound α).det) {π} (p : μ.coprime_polynomial_existence α π) :
    Real (pull c u p) P ((π : μ.M →+* μ.M).comp φ) (𝓔.map π * (le_pow_base_bound α).map (algebraMap ℂ μ.M)) := by
  obtain ⟨Y, e⟩ := full_rank_right_inverse_exists re.lie.1
  have l : ∀ x, (le_pow_base_bound α).map (algebraMap ℂ μ.M) * ad D.L μ.M x = ad D.L μ.M ((le_pow_base_bound α).map (algebraMap ℂ μ.M) *ᵥ x) *
      (le_pow_base_bound α).map (algebraMap ℂ μ.M) := by
    have := circulant_intertwining_ring_hom_map h.1 ((algebraMap ℂ μ.M).comp (Rat.castHom ℂ))
    simp only [Matrix.map_map, Function.comp_def, map_intCast] at this
    exact this
  refine ⟨fun b => ⟨congrArg π (re.co b).1, fun a => (congrArg π ((re.co b).2.1 a)).trans (conjugate_derivation_eval _ _).symm, ?_, ?_⟩,
    right_inverse_implies_full_rank (X := (le_pow_base_bound α)⁻¹.map (algebraMap ℂ μ.M) * Y.map π) ?_, fun x => ?_⟩
  · rw [pull_row_formula, ← (re.co b).2.2.1, ← vecMul_vecMul]
    exact congrArg (· ᵥ* _) (funext fun k => ((π : μ.M →+* μ.M).map_vecMul _ _ k).symm)
  · refine (derivation_map_mul_product_rule (((pull c u p).δ b).restrictScalars ℤ) _ _).trans ?_
    rw [show ((le_pow_base_bound α).map (algebraMap ℂ μ.M)).map (((pull c u p).δ b).restrictScalars ℤ) = 0 from Matrix.ext fun _ _ =>
      ((pull c u p).δ b).map_algebraMap _, Matrix.mul_zero, add_zero, ← Matrix.mul_assoc]
    exact congrArg (· * _) ((Matrix.ext fun _ _ => conjugate_derivation_eval _ _ : _ = (𝓔.map (c.δ b)).map π).trans
      ((congrArg (·.map π) (re.co b).2.2.2).trans Matrix.map_mul))
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (Y.map π), ← Matrix.map_mul, mul_nonsing_inv _ u,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  · have := circulant_intertwining_ring_hom_map re.lie.2 (π : μ.M →+* μ.M) ((le_pow_base_bound α).map (algebraMap ℂ μ.M) *ᵥ x)
    simp only [Matrix.map_map, Function.comp_def, map_intCast] at this
    rw [Matrix.mul_assoc, l, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mulVec_mulVec]
    exact congrArg (· * _) this

theorem delta_composition_expansion (j : Fin n) (r : vec_2 D.n μ.M) : c'.δ j ∘ r = ∑ i, c'.δ j (c.t i) • c.δ i ∘ r :=
  funext fun k => by rw [Finset.sum_apply]; exact delta_basis_expansion c c' j _
theorem row_expansion_formula (b : Fin n) : c'.row [] b = ∑ i, c.δ i (c'.t b) • c.row [] i :=
  funext fun k => by rw [Finset.sum_apply]; exact (c.ch _ _).trans (sum_congr rfl fun _ _ => mul_comm _ _)
variable {ψ : F →+* μ.M} {φ : A →+* F} {φ' : A' →+* F}
theorem factorization_through_range (h_out_component : P'.base_change_data) (re : Real c P (ψ.comp φ) 𝓔) (constant_real_part_h_lder : Real c' P' (ψ.comp φ') term_eqemvi)
    (s : ∀ i f, c.δ i (ψ f) ∈ ψ.range) (s' : ∀ i f, c'.δ i (ψ f) ∈ ψ.range) : ∃ e : sq_matrix N F, term_eqemvi = e.map ψ * 𝓔 := by
  let U : AddSubmonoid (vec_2 D.n μ.M) := ⟨⟨{r | ∃ e : vec_2 N F, r = (ψ ∘ e) ᵥ* 𝓔}, by
    rintro _ _ ⟨e, rfl⟩ ⟨e', rfl⟩
    exact ⟨e + e', (add_vecMul _ _ _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun i => (map_add ψ _ _).symm))⟩⟩,
    0, (zero_vecMul _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun i => (map_zero ψ).symm))⟩
  have submatrix_2 : ∀ a ∈ ψ.range, ∀ r ∈ U, a • r ∈ U := by
    rintro _ ⟨a, rfl⟩ _ ⟨e, rfl⟩
    exact ⟨a • e, (smul_vecMul _ _ _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun i => (map_mul ψ _ _).symm))⟩
  choose e he using basis_element_in_submonoid h_out_component constant_real_part_h_lder U (fun a => submatrix_2 _ ⟨_, rfl⟩) fun w b => by
    induction w with
    | nil => exact row_expansion_formula (c := c) b ▸ U.sum_mem fun i _ => submatrix_2 _ ((constant_real_part_h_lder.co b).1 ▸ s i _) _ ⟨φ ∘ P.l i, (re.co i).2.2.1.symm⟩
    | cons j w ih =>
      refine (congrArg (· ∈ U) (delta_composition_expansion (c := c) j _)).mpr (U.sum_mem fun i _ => submatrix_2 _ ((re.co i).1 ▸ s' j _) _ ?_)
      obtain ⟨e, he⟩ := ih
      choose f hf using fun k => s i (e k)
      refine (congrArg (· ∈ U) ((congrArg (c.δ i ∘ ·) he).trans (derivation_vec_mul_product_rule ((c.δ i).restrictScalars ℤ) _ 𝓔))).mpr
        (U.add_mem ⟨f, congrArg (· ᵥ* 𝓔) (funext hf).symm⟩ ⟨e ᵥ* (P.Γ i).map φ, (congrArg _ (re.co i).2.2.2).trans ?_⟩)
      exact (vecMul_vecMul _ _ _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun k => (ψ.map_vecMul _ _ k).symm))
  exact ⟨of e, Matrix.ext fun i => congrFun (he i)⟩

theorem eta_properties (property_N : almost_complex_lattice_automorphic.N.structural_axioms) (cons_vector_def : frame_orthogonality_property) (inj : Function.Injective ψ) (ok : P.base_change_data) (h_out_component : P'.base_change_data) (re : Real c P (ψ.comp φ) 𝓔)
    (constant_real_part_h_lder : Real c' P' (ψ.comp φ') term_eqemvi) {d : Fin n → Derivation ℤ F F} (s : ∀ i f, ψ (d i f) = c.δ i (ψ f))
    (s' : ∀ i f, c'.δ i (ψ f) ∈ ψ.range) : ∃ e, P.equivalence_conditions φ P' φ' d e ∧ term_eqemvi = e.map ψ * 𝓔 := by
  obtain ⟨e, he⟩ := factorization_through_range h_out_component re constant_real_part_h_lder (fun i f => ⟨_, s i f⟩) s'
  obtain ⟨e', coroot_commutes_with_other_e⟩ := factorization_through_range ok constant_real_part_h_lder re s' fun i f => ⟨_, s i f⟩
  obtain ⟨Y, hY⟩ := full_rank_right_inverse_exists re.lie.1
  obtain ⟨Y', hY'⟩ := full_rank_right_inverse_exists constant_real_part_h_lder.lie.1
  have t : ∀ i b, ψ (d i (φ' (P'.t b))) = c.δ i (c'.t b) := fun i b => (s i _).trans (congrArg _ (constant_real_part_h_lder.co b).1)
  have am : ∀ x, (P.ad φ x).map ψ = P.ad (ψ.comp φ) (ψ ∘ x) := linear_combination_commutes_with_ring_map_evaluation_lift_propagation ψ _
  have am' : ∀ x, (P'.ad φ' x).map ψ = P'.ad (ψ.comp φ') (ψ ∘ x) := linear_combination_commutes_with_ring_map_evaluation_lift_propagation ψ _
  have eval_mv_poly_map : ∀ x, term_eqemvi *ᵥ Y *ᵥ (ψ ∘ x) = ψ ∘ (e *ᵥ x) := fun x => by
    rw [mulVec_mulVec, he, Matrix.mul_assoc, hY, mul_one, ring_hom_map_matVec_mul]
  have inverse_right_mul_eq_one : ∀ {ι κ : Type} {S T : Matrix ι κ F}, S.map ψ = T.map ψ → S = T := fun h => map_injective inj h
  refine ⟨e, ⟨fun i => ⟨fun a => inj ((s i _).trans ((re.co i).2.1 a).symm), fun a => inj ?_⟩, ⟨.of_mul_eq_one e'
    (inverse_right_mul_eq_one (lift_factorization_existence hY' ?_)), fun x => inverse_right_mul_eq_one (lift_factorization_existence hY ?_)⟩, inj.comp_left ?_, fun i => inverse_right_mul_eq_one (lift_factorization_existence hY ?_),
    inverse_right_mul_eq_one (lift_factorization_existence hY (Matrix.ext fun b => congrFun ?_))⟩, he⟩
  · rw [s, delta_basis_expansion c' c, map_sum]
    exact sum_congr rfl fun j _ => ((map_mul _ _ _).trans (congrArg₂ _ (t i j) ((constant_real_part_h_lder.co j).2.1 a))).symm
  · rw [Matrix.map_mul, Matrix.mul_assoc, ← coroot_commutes_with_other_e, ← he, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  · have := re.lie.2 (Y *ᵥ (ψ ∘ x))
    rw [mulVec_mulVec, hY, one_mulVec] at this
    rw [Matrix.map_mul, Matrix.map_mul, am, am', Matrix.mul_assoc, Matrix.mul_assoc, ← this, ← Matrix.mul_assoc, ← he, constant_real_part_h_lder.lie.2, eval_mv_poly_map]
  · obtain ⟨a0, a1⟩ := inverse_matrix_row_dot_product_identity ok re hY
    obtain ⟨index_three, bound_iterated⟩ := inverse_matrix_row_dot_product_identity h_out_component constant_real_part_h_lder hY'
    have := eval_agree_on_rows h_out_component constant_real_part_h_lder ((hermitian_det_algebraic_integer c' property_N cons_vector_def index_three bound_iterated).2.2 (Y *ᵥ (ψ.comp φ ∘ P.h) - Y' *ᵥ (ψ.comp φ' ∘ P'.h)) fun u b l => by
      rw [dotProduct_sub]
      match u, l with
      | [], _ =>
        rw [index_three, row_expansion_formula (c := c) b]
        simp only [sum_dotProduct, smul_dotProduct, a0, smul_zero, sum_const_zero, sub_zero]
      | [i], _ =>
        have q : ∀ j, c.δ j ∘ c'.row [] b = ∑ a, (c.δ a (c'.t b) • c.row [j] a + c.δ j (c.δ a (c'.t b)) • c.row [] a) := fun j =>
          funext fun k => by
            rw [row_expansion_formula (c := c) b, Function.comp_apply, Finset.sum_apply, Finset.sum_apply, map_sum]
            exact sum_congr rfl fun a _ => ((c.δ j).leibniz _ _).trans (congrArg _ (mul_comm _ _))
        rw [bound_iterated, show c'.row [i] b = _ from delta_composition_expansion (c := c) i (c'.row [] b)]
        simp only [q, sum_dotProduct, smul_dotProduct, add_dotProduct, a0, a1, smul_eq_mul, mul_zero, add_zero, mul_ite, mul_neg,
          mul_one, sum_ite_eq, mem_univ, if_true, sum_neg_distrib, ← delta_basis_expansion c c', c'.dt]
        split_ifs <;> simp)
    rw [mulVec_mulVec, constant_real_part_h_lder.lie.2, ← mulVec_mulVec, mulVec_sub term_eqemvi, mulVec_mulVec _ term_eqemvi Y', hY', one_mulVec,
      show term_eqemvi *ᵥ Y *ᵥ (ψ.comp φ ∘ P.h) = ψ ∘ (e *ᵥ (φ ∘ P.h)) from eval_mv_poly_map (φ ∘ P.h)] at this
    have q : ψ ∘ (e *ᵥ (φ ∘ P.h) - φ' ∘ P'.h) = ψ ∘ (e *ᵥ (φ ∘ P.h)) - ψ.comp φ' ∘ P'.h := funext fun i => map_sub ψ _ _
    beta_reduce
    rw [ring_hom_map_matVec_mul, am', q]
    exact this
  · have a := derivation_map_mul_product_rule ((c.δ i).restrictScalars ℤ) (e.map ψ) 𝓔
    rw [← he, show 𝓔.map ((c.δ i).restrictScalars ℤ) = _ from (re.co i).2.2.2] at a
    rw [Matrix.map_add _ (map_add ψ), Matrix.map_mul, Matrix.map_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← he,
      show (e.map (d i)).map ψ = (e.map ψ).map ((c.δ i).restrictScalars ℤ) from Matrix.ext fun _ _ => s i _,
      show (P'.derivation_image φ' (d i)).map ψ = ∑ j, c.δ i (c'.t j) • (P'.Γ j).map (ψ.comp φ') from Matrix.ext fun _ _ => by
        simp [subspace_data_structure.derivation_image, Matrix.sum_apply, t], Matrix.sum_mul]
    simp only [Matrix.smul_mul, fun j => (constant_real_part_h_lder.co j).2.2.2.symm]
    exact a.symm.trans (Matrix.ext fun p q => by rw [Matrix.sum_apply]; exact delta_basis_expansion c' c i _)
  · rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← he]
    exact (constant_real_part_h_lder.co b).2.2.1.trans ((row_expansion_formula (c := c) b).trans ((sum_congr rfl fun i _ =>
      congrArg₂ _ (t i b).symm (re.co i).2.2.1.symm).trans (vecMul_eq_sum _ _).symm))

theorem projection_is_surjective {T : structure_equiv_lift} (va : main_axiom_system) {g : T.G} {π} (p : rho_structure g π) : Function.Surjective π := fun f =>
  let ⟨π', q, _⟩ := (va T).2.1 g⁻¹
  ⟨π' f, T.φ.injective (by
    obtain ⟨a, b, -, e⟩ := IsFractionRing.div_surjective T.R (T.φ f)
    rw [p, q, ← e, map_div₀, map_div₀, ext_iota_commutes, ext_iota_commutes, ext_iota_commutes, ext_iota_commutes]
    simp [← AlgEquiv.mul_apply, ← map_mul])⟩

theorem final_assembly_result (property_N : almost_complex_lattice_automorphic.N.structural_axioms) (va : main_axiom_system) (cons_vector_def : frame_orthogonality_property) : compatibility_transfer_condition_frame_derivation_lift :=
    fun T D o m K μ ψ N n a a' c c' A A' P P' 𝓔 term_eqemvi g π π' _ ok h_out_component _ _ s re constant_real_part_h_lder p p' e => by
  obtain ⟨_, -, h, -⟩ := (o.inj.2 _).1 ⟨g, rfl⟩
  have := real_pullback_compatibility constant_real_part_h_lder h (group_element_matrix_unit_determinant g) p'
  rw [show RingHom.comp _ _ = ψ.comp (π.comp A'.subtype) from RingHom.ext fun f => (e f).symm] at this
  exact eta_properties property_N cons_vector_def ψ.injective ok h_out_component re this (fun i f => (s i f).1) fun i => (projection_is_surjective va p).forall.2 fun f =>
    ⟨π (a'.d i f), by rw [e, e, (s i f).2]; exact (conjugate_derivation_eval _ _).symm⟩

theorem real_composition_transfer {φ : A' →+* μ.M} {ι : A →+* A'} {𝒬} (up : P.p_adic_field_data ι 𝒬 P') (re : Real c P' φ 𝓔) : Real c P (φ.comp ι) 𝓔 :=
  let ⟨_, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, _, h_snd_bound⟩ := up
  ⟨fun b => ⟨(congrArg φ (h_snd_bound b).1).symm.trans (re.co b).1, fun a => (congrArg φ ((h_snd_bound b).2.2 a)).symm.trans ((re.co b).2.1 _),
    (double_submodule_via_product ▸ (re.co b).2.2.1 :), ((h_snd_bound b).2.1 ▸ (re.co b).2.2.2 :)⟩, re.lie.1, fun x => (re.lie.2 x).trans (by
      simp only [subspace_data_structure.ad, triple_product_of_t_minus_one_is_zero]; rfl)⟩
theorem realization_matrix_identity {φ : A →+* μ.M} (ok : P.base_change_data) (re : Real c P φ 𝓔) {π : μ.M →+* μ.M} {G : sq_matrix D.n μ.M} (fx : ∀ f, π (φ f) = φ f)
    (h : ∀ w b, (π ∘ c.row w b) ᵥ* G = c.row w b) : 𝓔.map π * G = 𝓔 := Matrix.ext fun i => congrFun (basis_element_in_submonoid ok re
  ⟨⟨{r | (π ∘ r) ᵥ* G = r}, fun {r r'} (a : _ = _) (b : _ = _) => show _ = _ by
    rw [show π ∘ (r + r') = π ∘ r + π ∘ r' from funext fun _ => map_add π _ _, add_vecMul, a, b]⟩, show _ = _ by
      rw [show π ∘ (0 : vec_2 D.n μ.M) = 0 from funext fun _ => map_zero π, zero_vecMul]⟩ (fun f r (a : _ = _) => show _ = _ by
        rw [show π ∘ (φ f • r) = φ f • π ∘ r from funext fun _ => by simp [fx], smul_vecMul, a]) h i)
theorem map_transfer_residue_etale_existence_2 {s : CoefficientData} {P : subspace_data_structure A s.N n} {ε : A →+* A'} {g} (h : lie_subalgebra_carrier_condition P ε g) (σ : A' →+* F) : lie_subalgebra_carrier_condition P (σ.comp ε) (g.map σ) :=
  ⟨h.1.map σ.mapMatrix, fun x => by
    have := circulant_intertwining_ring_hom_map h.2.1 σ x
    simp only [Matrix.map_map, Function.comp_def, map_intCast] at this
    exact this, by
    have := congrArg (·.map σ) h.2.2
    simp only [Matrix.map_mul, subspace_data_structure.ad, linear_combination_commutes_with_ring_map_evaluation_lift_propagation, map_compat_evaluation_lift_propagation] at this
    exact this⟩

theorem delta_i (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (field_special_element_in_closure : almost_complex_lattice_automorphic.F.special_element_in_closure) (va : main_axiom_system) (combine_tori : hypotheses_implies_contradiction) (cons_vector_def : frame_orthogonality_property) (nn : joint_property_prop) (fr : realization_and_frame_condition) : separable_minpoly_factorization :=
    fun D s l H ν 𝒬 E₀ sh alternating_form T o m K μ ψ a c x L P 𝓔 span_of_algebra_map_image t_is_divisible_by_p embed_single_coord hL ok re => by
  have r := t_is_divisible_by_p x embed_single_coord
  have hy := r.1
  obtain ⟨⟨term_cetfuu, inv_apply_2⟩, ⟨𝒟, inv_gamma_mul_eq_one⟩, -⟩ := sh.inv
  replace inv_apply_2 := fun g => (inv_apply_2 ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 term_cetfuu.factorial_ne_zero)⟩ g).1
  obtain ⟨X, hX⟩ := full_rank_right_inverse_exists alternating_form.2.1.1
  obtain ⟨S, hS⟩ := combine_tori _ _ L P ∅ ok
  have pt : ∀ y, c.structure_morphism y → (∀ f : S, ψ f.1 ∈ μ.O y) → IsUnit (𝓔 * X.map (algebraMap ℂ μ.M)).det ∧ ∀ Q ∈ 𝒬, ∀ j, ∃ z,
      set_indicator_representation μ y ((block_extract_lower_right (Int.castRingHom _) (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ Q).coeff j) z ∧ (D.matrix_entrywise_bounded_analytic y → IsAlgebraic ℚ z) := fun y r h => by
    obtain ⟨η, e⟩ := (μ.hom y r.1).1
    let B := (μ.O y).toSubring.comap (ψ.comp L.subtype)
    obtain ⟨P₁, h_exists_14, up⟩ := hS B B.subtype Subtype.val_injective (fun f p => ⟨⟨f, h ⟨f, p⟩⟩, rfl⟩) fun i f =>
      ⟨⟨_, (congrArg (· ∈ μ.O y) ((re.co i).2.1 f)).mpr ((r.2 i).2 _ f.2)⟩, rfl⟩
    obtain ⟨ε, hε⟩ : ∃ ε : B →+* ℂ, ∀ f, μ.val y (ψ f.1) = ε f :=
      ⟨η.toRingHom.comp (((ψ.comp L.subtype).comp B.subtype).codRestrict (μ.O y) fun f => f.2), fun f => (e ⟨_, f.2⟩).symm⟩
    obtain ⟨p, ⟨g, k, m, gi, q⟩, -⟩ := fr D s l H ν 𝒬 E₀ sh alternating_form K μ c B P₁ _ 𝓔 y ε h_exists_14 (real_composition_transfer up re) r fun f => ⟨f.2, hε f⟩
    have q' : g * (𝓔.map (μ.val y) * X) = k := by rw [← Matrix.mul_assoc, q, Matrix.mul_assoc, hX, mul_one]
    have d := right_ne_zero_of_mul ((det_mul _ _).symm.trans_ne (q' ▸ ((isUnit_iff_isUnit_det _).1 ((inv_apply_2 k).1 m).1.1).ne_zero))
    obtain ⟨u, w⟩ := (matrix_entrywise_approximation.mul r.1 (S' := 𝓔.map (μ.val y)) (fun i j => ⟨p i j, rfl⟩) (.const r.1 X)).action_preserves_membership r.1 d
    obtain ⟨W, w_of_EE_identity, w_of_WEx_identity⟩ := lift r.1 w e
    refine ⟨u, fun Q a j => ⟨(block_extract_lower_right (Int.castRingHom ℂ) g Q).coeff j, ?_, fun cm => ?_⟩⟩
    · rw [← mul_nonsing_inv_cancel_right _ g d.isUnit, q', block_mul, ((inv_apply_2 k).1 m).2 Q a, eval_matrix_map_simplify, ← w_of_EE_identity, ← w_of_WEx_identity,
        RingHom.ext_int (Int.castRingHom μ.M) ((μ.O y).val.toRingHom.comp (Int.castRingHom _)),
        RingHom.ext_int (Int.castRingHom ℂ) (η.toRingHom.comp (Int.castRingHom _)), ← eval_matrix_map_commute, ← eval_matrix_map_commute, MvPolynomial.coeff_map,
        MvPolynomial.coeff_map]
      exact ⟨Subtype.property _, (e _).symm⟩
    obtain ⟨x, rfl⟩ := o.im.1.ge r.1
    have matrix_entry_bound_conjTranspose : Countable algebraic_closure_Q_in_C.toSubfield :=
      ((Algebraic.countable ℚ ℂ).mono fun x (a : x ∈ algebraic_closure_Q_in_C) => mem_algebraicClosure_iff.1 a).to_subtype
    have b : _ ∈ algebraicClosure algebraic_closure_Q_in_C ℂ := mem_algebraicClosure_iff.2 ((a2 _ matrix_entry_bound_conjTranspose).2.1 ((block_extract_lower_right (Int.castRingHom ℂ) g Q).coeff j)
      ((𝒟.finite_toSet.image fun δ => (block_extract_lower_right (Int.castRingHom ℂ) (le_pow_base_bound δ * g) Q).coeff j).countable.mono (by
        rintro _ ⟨σ, f, rfl⟩
        have g' := map_transfer_residue_etale_existence_2 gi σ.toRingHom
        rw [show σ.toRingHom.comp ε = ε from RingHom.ext fun b => f _ (mem_algebraicClosure_iff.2
          (span_of_algebra_map_image.cm x cm _ _ ((span_of_algebra_map_image.val _ _ _).2 ⟨b.2, hε b⟩)))] at g'
        have u := (isUnit_iff_isUnit_det _).1 gi.1
        obtain ⟨δ, p, k, m, t⟩ := inv_gamma_mul_eq_one (g.map σ.toRingHom * g⁻¹) ⟨g'.1.mul (isUnit_nonsing_inv_iff.2 gi.1), fun z => by
          obtain ⟨z, rfl⟩ := mulVec_surjective_iff_isUnit.2 gi.1 z
          refine gi.1.mul_right_cancel ?_
          rw [← sh.constant_direction_field.1, mul_assoc _ _ g, ← gi.2.1, mulVec_mulVec, mul_assoc _ _ g, ← mul_assoc, nonsing_inv_mul_cancel_right _ _ u,
            g'.2.1]⟩
        refine ⟨δ, p, Eq.trans (congrArg (fun x : MvPolynomial (Fin s.N) ℂ => x.coeff j) ?_)
          (MvPolynomial.coeff_map σ.toRingHom (block_extract_lower_right (Int.castRingHom ℂ) g Q) j)⟩
        rw [eval_matrix_map_commute, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom ℂ), ← nonsing_inv_mul_cancel_right _ (g.map _) u, t,
          mul_assoc, block_mul _ k, ((inv_apply_2 k).1 m).2 Q a, eval_matrix_map_simplify])))
    rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at b
    obtain ⟨z, b⟩ := b
    exact b ▸ mem_algebraicClosure_iff.1 z.2
  have lm := L_mem_WL span_of_algebra_map_image hL
  obtain ⟨u, p0⟩ := pt _ r fun f => lm f
  have nb := ((eventually_in_nhds_set r).and (open_set_eventually_nearby hy fun f : S => lm f)).mono fun y h => (pt y h.1 h.2).2
  have one_le_y_x := (Matrix.mul_assoc _ _ _).symm.trans (mul_nonsing_inv _ u)
  have w : (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ * 𝓔 = E₀.map (algebraMap ℂ μ.M) := by
    refine (congrArg _ (ext_of_mulVec_single fun j => ?_)).trans (Matrix.nonsing_inv_mul_cancel_left _ _ u)
    rw [Matrix.mul_assoc, ← Matrix.map_mul, ← mulVec_mulVec]
    refine eval_agree_on_rows ok re fun w b => sub_eq_zero.1 ((dotProduct_sub _ _ _).symm.trans (Eq.trans (congrArg _ (funext fun i => ?_))
      ((cons_vector_def D K μ _ c).1 (Pi.single j 1 - (X * E₀) *ᵥ Pi.single j 1) ((alternating_form.2.1.2.2.1 _).1 (by
        rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hX, Matrix.one_mul, sub_self])) w b)))
    simp only [mulVec_single_one, Function.comp_apply, Pi.sub_apply, map_sub, Pi.single_apply, apply_ite (algebraMap ℂ μ.M),
      map_one, map_zero]
    rfl
  generalize (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ = W at p0 nb one_le_y_x w
  suffices ∀ Q ∈ 𝒬, ∃ τ, MvPolynomial.map (ψ.comp L.subtype) τ = block_extract_lower_right (Int.castRingHom _) W Q by
    choose! τ h using this
    exact ⟨τ, fun Q a => by rw [← eval_matrix_map_simplify, h Q a, ← block_mul, w]⟩
  refine fun Q q => MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun z p => ?_
  obtain ⟨j, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p
  obtain ⟨k, z, g, f, li, ⟨i, g_at_base⟩, h⟩ := three_term_max_bound span_of_algebra_map_image hL (fun _ : Unit => (block_extract_lower_right (Int.castRingHom _) W Q).coeff j) fun _ =>
    ⟨(p0 Q q j).choose_spec.1.1, fun γ p π t => (MvPolynomial.coeff_map (π : μ.M →+* μ.M) (block_extract_lower_right (Int.castRingHom _) W Q) j).symm.trans
      (congrArg (fun x : MvPolynomial (Fin s.N) μ.M => x.coeff j) (by
      have fx := fun f : L => galois_fixes_psi_image span_of_algebra_map_image va p t ((hL _).1 f.2).choose_spec
      obtain ⟨β, bound_iterated, k_leq_R_bound⟩ := span_of_algebra_map_image.tag_of γ p
      have e : 𝓔.map (π : μ.M →+* μ.M) * (le_pow_base_bound (o.mat γ)).map (algebraMap ℂ μ.M) = 𝓔 := realization_matrix_identity ok re fx
        (automorphism_row_dot_product_identity (group_element_matrix_unit_determinant γ) t fun b => (re.co b).1 ▸ fx _)
      have e' : W.map (π : μ.M →+* μ.M) * 𝓔 = (E₀ * matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D β).map (algebraMap ℂ μ.M) := by
        rw [← e, ← Matrix.mul_assoc, ← Matrix.map_mul, w, k_leq_R_bound, Matrix.map_mul]
        exact congrArg₂ _ (Matrix.ext fun _ _ => π.commutes _) (Matrix.ext fun _ _ => congrArg (algebraMap ℂ μ.M) (Rat.cast_intCast _))
      have n := congrArg (MvPolynomial.map (algebraMap ℂ μ.M)) (nn D s l H ν 𝒬 E₀ sh alternating_form β bound_iterated Q q)
      rw [eval_matrix_map_commute, eval_matrix_map_commute, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _), ← e', ← w] at n
      rw [eval_matrix_map_commute, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _), ← mul_one (W.map _), ← one_le_y_x, ← Matrix.mul_assoc, block_mul, n,
        ← block_mul, Matrix.mul_assoc, one_le_y_x, mul_one]))⟩
  replace nb := nb.mono fun y h => h Q q j
  generalize (block_extract_lower_right (Int.castRingHom _) W Q).coeff j = t at h nb
  have e : t * ψ (g i) + -ψ (f i ()) = 0 := ((μ.hom _ hy).2.2.2 _ (add_mem (mul_mem (nb.self_of_nhdsWithin hy).choose_spec.1.1
    (lm _)) (neg_mem (lm _)))).2.2.2.2.1 (integrand field_special_element_in_closure (by
      filter_upwards [nb, open_set_eventually_nearby hy fun i => lm (g i), open_set_eventually_nearby hy fun i => lm (f i ()), self_mem_nhdsWithin] with y ⟨v, t1, t2⟩ p p' m
      have ev := fun i => (t1.mul m ⟨p i, rfl⟩).add m (set_indicator_representation.neg_2 m ⟨p' i, rfl⟩)
      refine ⟨matrix_to_complex K.tochart_data_structure m ((μ.hom y m).2.2.2 _ (ev i).1).2.2.2.1, fun cm => (ev i).2.trans ?_⟩
      obtain ⟨x, rfl⟩ := o.im.1.ge m
      have al := fun g (p : ψ g ∈ μ.O (o.pr x)) => mem_algebraicClosure_iff.2 (span_of_algebra_map_image.cm x cm g _ ((span_of_algebra_map_image.val _ _ _).2 ⟨p, rfl⟩))
      refine congrArg Subtype.val (Fintype.linearIndependent_iff.1 li (fun i => ⟨_, add_mem (mul_mem
        (mem_algebraicClosure_iff.2 (t2 cm)) (al _ (p i))) (neg_mem (al _ (p' i)))⟩) ((sum_congr rfl fun i _ => mul_comm _ _).trans
          ((set_indicator_representation.height_sum_le_bounded_arithmetic_instances_3 m (fun i => (ev i).smul m (z i)) univ).2.symm.trans ?_)) i)
      simp only [smul_add, smul_neg, sum_add_distrib, sum_neg_distrib, ← mul_smul_comm, ← mul_sum, h (), add_neg_cancel]
      exact (set_indicator_representation.integrable_zero_2 m).2))
  exact ⟨f i () * ⟨_, inverse_in_L_when_nonzero span_of_algebra_map_image hL va _ g_at_base⟩, ((map_mul ψ _ _).trans (congrArg _ (map_inv₀ ψ _))).trans
    (by rw [← add_neg_eq_zero.1 e, mul_inv_cancel_right₀ fun z : ψ (g i) = 0 => g_at_base (by rw [z]; exact (set_indicator_representation.integrable_zero_2 hy).2)])⟩

end almost_complex_lattice_automorphic.evaluation_subspace.P
