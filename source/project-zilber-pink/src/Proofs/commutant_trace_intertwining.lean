import Proofs.rational_linear_map_matrix
import Proofs.centralizer_embedding

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.affine_map_intertwining
open Matrix Finset almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Top.U
open W (integrality_conditions_main over_morphism_component_properties commutant_of_lie_element irreducibility_and_nonzero theta_functoriality)
open E.centralizer_idempotent_matrix_embedding (compose_single mem_centralizer_iff_commute_eigenspace_valuation_conjugation ad_embed_eq_mapMatrix rational_centralizer_maps_to_R centralizer_elements_commute_under_action rat_vec_embedding_respects_sub)
variable {F : Type} [Field F] [NumberField F] {n m k : ℕ} {ε : sq_matrix n F} {P : Matrix (Fin n) (Fin m) F}
abbrev field_trace (F : Type) [Field F] [NumberField F] : F →ₗ[ℚ] ℚ := Algebra.trace ℚ F
theorem trace_injective_on_matrices {A B : Matrix (Fin n) (Fin m) F} (h : ∀ f : F, (f • A).map (field_trace F) = (f • B).map (field_trace F)) : A = B := Matrix.ext fun i j =>
  sub_eq_zero.1 ((traceForm_nondegenerate ℚ F).1 _ fun f => by
    rw [Algebra.traceForm_apply, mul_comm, mul_sub, map_sub, sub_eq_zero]; exact congrFun₂ (h f) i j)
variable (P) in
def respects_quadratic_scaling : Subalgebra ℚ (sq_matrix n F × sq_matrix m ℚ) := ((iterated_power_tower_bounded_height_finiteness P).restrictScalars ℚ).comap ((AlgHom.id ℚ _).prodMap (to_rat_alg_hom F))
theorem nat_literal_bound {A B} : (A, B) ∈ respects_quadratic_scaling P ↔ P * map_int_poly_to_rat F B = A * P := .rfl
theorem commutant_preserved_under_ring_hom (τ : F →+* ℝ) {A B} (h : (A, B) ∈ respects_quadratic_scaling P) : P.map τ * over_morphism_component_properties B = A.map τ * P.map τ := by
  rw [← Matrix.map_mul, ← nat_literal_bound.1 h, Matrix.map_mul, map_ring_hom_ofR]; rfl
variable (P) in
def theta_specialization (ψ : sq_matrix n ℚ) : sq_matrix m ℚ := (Pᵀ * map_int_poly_to_rat F ψ * P).map (field_trace F)
theorem val_adjugate {ψ : sq_matrix n ℚ} {A B A' B'} (h : (A, B) ∈ respects_quadratic_scaling P) (h' : (A', B') ∈ respects_quadratic_scaling P) (e : Aᵀ * map_int_poly_to_rat F ψ = map_int_poly_to_rat F ψ * A') :
    Bᵀ * theta_specialization P ψ = theta_specialization P ψ * B' := by
  rw [theta_specialization, ← map_matrix_mul_rational_left, ← map_matrix_mul_rational_right, Matrix.mul_assoc _ P, nat_literal_bound.1 h', ← Matrix.mul_assoc (_ * _), Matrix.mul_assoc _ _ A', ← e, ← Matrix.mul_assoc Pᵀ,
    ← transpose_mul, ← nat_literal_bound.1 h, transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]; rfl
theorem trace_decomposition_of_conjugated {κ : Type} [Fintype κ] {τ : κ → F →+* ℝ} (h : ∀ x, (field_trace F x : ℝ) = ∑ i, τ i x) (ψ : sq_matrix n ℚ) :
    over_morphism_component_properties (theta_specialization P ψ) = ∑ i, (P.map (τ i))ᵀ * over_morphism_component_properties ψ * P.map (τ i) := Matrix.ext fun a b => (h _).trans (by
  rw [Matrix.sum_apply]
  exact sum_congr rfl fun i _ => by rw [show over_morphism_component_properties ψ = _ from (map_ring_hom_ofR (τ i) ψ).symm, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]; rfl)
variable (ε P) in
structure equiv_data_structure_approximation_exponent_transfer : Prop where
  fix : ε * P = P
  inj : ∀ x, P *ᵥ p_adic_val F x = 0 → x = 0
  surj_onto_image : ∀ w, ∃ x, P *ᵥ p_adic_val F x = ε *ᵥ w
namespace equiv_data_structure_approximation_exponent_transfer
variable (h : equiv_data_structure_approximation_exponent_transfer ε P)
include h
theorem vector_injectivity_under_P {x y : vec_2 m ℚ} (e : P *ᵥ p_adic_val F x = P *ᵥ p_adic_val F y) : x = y := sub_eq_zero.1 (h.inj _ (by rw [rat_vec_embedding_respects_sub, mulVec_sub, e, sub_self]))
theorem P_cast_injective_on_matrices {A B : Matrix (Fin m) (Fin k) ℚ} (e : P * map_int_poly_to_rat F A = P * map_int_poly_to_rat F B) : A = B :=
  ext_iff_mulVec.2 fun v => h.vector_injectivity_under_P (by rw [← matrix_rat_cast_vec_mul, ← matrix_rat_cast_vec_mul, mulVec_mulVec, mulVec_mulVec, e])
theorem reduction_type_nonempty (A : Matrix (Fin n) (Fin k) F) : ∃ B : Matrix (Fin m) (Fin k) ℚ, P * map_int_poly_to_rat F B = ε * A := by
  choose x hx using fun j => h.surj_onto_image fun i => A i j
  exact ⟨of fun a j => x j a, Matrix.ext fun i j => congrFun (hx j) i⟩
theorem eq_of_forall_mul_equiv {A B : sq_matrix n F} (e : A * P = B * P) : A * ε = B * ε := by
  obtain ⟨C, c⟩ := h.reduction_type_nonempty (1 : sq_matrix n F)
  rw [← mul_one ε, ← c, ← Matrix.mul_assoc, e, Matrix.mul_assoc]
theorem identity_is_polynomial_growth : ε * ε = ε := (h.eq_of_forall_mul_equiv (h.fix.trans (Matrix.one_mul P).symm)).trans (one_mul ε)
theorem ex {A : sq_matrix n F} (c : Commute A ε) : ∃ B, (A, B) ∈ respects_quadratic_scaling P :=
  (h.reduction_type_nonempty (A * P)).imp fun _ e => nat_literal_bound.2 (e.trans (by rw [← Matrix.mul_assoc, ← c.eq, Matrix.mul_assoc, h.fix]))
variable {A A' : sq_matrix n F} {B B' : sq_matrix m ℚ}
theorem relation_B_unique (a : (A, B) ∈ respects_quadratic_scaling P) (b : (A', B') ∈ respects_quadratic_scaling P) (e : A = A') : B = B' := h.P_cast_injective_on_matrices ((nat_literal_bound.1 a).trans (e ▸ (nat_literal_bound.1 b).symm))
theorem mapped_G_satisfies_condition (a : (A, B) ∈ respects_quadratic_scaling P) (b : (A', B') ∈ respects_quadratic_scaling P) (e : Commute A A') : B * B' = B' * B := h.relation_B_unique (product_le_pow_sum a b) (product_le_pow_sum b a) e
theorem commuting_A_from_commuting_B (a : (A, B) ∈ respects_quadratic_scaling P) (b : (A', B') ∈ respects_quadratic_scaling P) (c : A * ε = A) (c' : Commute A' ε) (e : B * B' = B' * B) : A * A' = A' * A := by
  have := h.eq_of_forall_mul_equiv ((nat_literal_bound.1 (product_le_pow_sum a b :)).symm.trans ((congrArg (P * map_int_poly_to_rat F ·) e).trans (nat_literal_bound.1 (product_le_pow_sum b a :))))
  rwa [mul_assoc, c'.eq, ← mul_assoc, c, mul_assoc, c] at this
theorem transpose_2 (e : (A, B) ∈ respects_quadratic_scaling P) : B.trace = field_trace F (A * ε).trace := by
  let T : vec_2 m ℚ →ₗ[ℚ] vec_2 n F := P.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ F).compLeft (Fin m)
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h.inj)
  have s : ∀ x, S (P *ᵥ p_adic_val F x) = x := LinearMap.congr_fun hS
  have : toLin' B = (S ∘ₗ ε.mulVecLin.restrictScalars ℚ) ∘ₗ (A.mulVecLin.restrictScalars ℚ ∘ₗ T) := LinearMap.ext fun x => by
    change B *ᵥ x = S (ε *ᵥ A *ᵥ P *ᵥ p_adic_val F x)
    rw [mulVec_mulVec _ A, ← nat_literal_bound.1 e, ← mulVec_mulVec, mulVec_mulVec _ ε, h.fix, matrix_rat_cast_vec_mul, s]
  rw [← trace_toLin'_eq, this, LinearMap.trace_comp_comm', ← E.centralizer_idempotent_matrix_embedding.trace_of_matrix_equals_algebraic_trace]
  refine congrArg _ (LinearMap.ext fun w => ?_)
  change A *ᵥ P *ᵥ p_adic_val F (S (ε *ᵥ w)) = (A * ε) *ᵥ w
  obtain ⟨x, hx⟩ := h.surj_onto_image w
  rw [← hx, s, hx, mulVec_mulVec]
theorem dual_rep {ψ : sq_matrix n ℚ} (s : εᵀ * map_int_poly_to_rat F ψ = map_int_poly_to_rat F ψ * ε) {C : Matrix (Fin m) (Fin n) ℚ} {f : F} (e : P * map_int_poly_to_rat F C = f • ε) :
    (f • (map_int_poly_to_rat F ψ * P)).map (field_trace F) = Cᵀ * theta_specialization P ψ := by
  rw [theta_specialization, ← map_matrix_mul_rational_left, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show map_int_poly_to_rat F Cᵀ = (map_int_poly_to_rat F C)ᵀ from rfl, ← transpose_mul, e, transpose_smul,
    Matrix.smul_mul, Matrix.smul_mul, s, Matrix.mul_assoc, h.fix]
theorem det {ψ : sq_matrix n ℚ} (s : εᵀ * map_int_poly_to_rat F ψ = map_int_poly_to_rat F ψ * ε) (d : ψ.det ≠ 0) : (theta_specialization P ψ).det ≠ 0 := fun z => by
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 z
  have : map_int_poly_to_rat F ψ * P * map_int_poly_to_rat F (replicateCol (Fin 1) x) = 0 := trace_injective_on_matrices fun f => by
    obtain ⟨C, c⟩ := h.reduction_type_nonempty (f • 1 : sq_matrix n F)
    rw [← Matrix.smul_mul, map_matrix_mul_rational_right, h.dual_rep s (c.trans (by rw [mul_smul_comm, mul_one])), Matrix.mul_assoc, ← replicateCol_mulVec, e]
    simp
  refine x0 (h.inj x (mulVec_injective_of_isUnit (((isUnit_iff_isUnit_det ψ).2 d.isUnit).map (to_rat_alg_hom F)) ?_))
  rw [mulVec_mulVec, mulVec_zero]
  exact funext fun i => congrFun₂ this i 0
theorem teichmuller_downward {c : sq_matrix m ℚ} (o : ∀ f : F, ∃ Ω, (f • 1, Ω) ∈ respects_quadratic_scaling P ∧ c * Ω = Ω * c) : ∃ C, (C, c) ∈ respects_quadratic_scaling P ∧ C * ε = C := by
  obtain ⟨C, e⟩ := h.reduction_type_nonempty (1 : sq_matrix n F)
  rw [mul_one] at e
  have : ∀ w, ∃ x, P *ᵥ p_adic_val F x = ε *ᵥ w ∧ (P * map_int_poly_to_rat F (c * C)) *ᵥ w = P *ᵥ p_adic_val F (c *ᵥ x) := fun w => gcd_in_span_bound (W :=
    { carrier := {w | ∃ x, P *ᵥ p_adic_val F x = ε *ᵥ w ∧ (P * map_int_poly_to_rat F (c * C)) *ᵥ w = P *ᵥ p_adic_val F (c *ᵥ x)}
      add_mem' := fun ⟨x, a, b⟩ ⟨y, a', b'⟩ => ⟨x + y, by
        simp only [mulVec_add, show ∀ x y : vec_2 m ℚ, p_adic_val F (x + y) = p_adic_val F x + p_adic_val F y from fun _ _ => funext fun _ => Rat.cast_add _ _, a, b, a', b',
          and_self]⟩
      zero_mem' := ⟨0, by simp [show p_adic_val F (0 : vec_2 m ℚ) = 0 from funext fun _ => Rat.cast_zero]⟩
      smul_mem' := fun f w ⟨x, a, b⟩ => let ⟨Ω, u, v⟩ := o f; ⟨Ω *ᵥ x, by
        rw [mulVec_mulVec _ c, v, ← mulVec_mulVec _ Ω, mulVec_smul, mulVec_smul, ← a, b, ← matrix_rat_cast_vec_mul Ω, ← matrix_rat_cast_vec_mul Ω, mulVec_mulVec, mulVec_mulVec,
          nat_literal_bound.1 u]
        simp [smul_mulVec]⟩ }) fun φ => ⟨C *ᵥ (φ ∘ w), by rw [← matrix_rat_cast_vec_mul, mulVec_mulVec, e]; rfl, by
      rw [mulVec_mulVec _ c, ← matrix_rat_cast_vec_mul, mulVec_mulVec]; rfl⟩
  have k : P * map_int_poly_to_rat F c = P * map_int_poly_to_rat F (c * C) * P := Matrix.ext fun i j => by
    obtain ⟨x, a, b⟩ := this (P *ᵥ p_adic_val F (Pi.single j 1))
    rw [mulVec_mulVec, h.fix] at a
    rw [h.vector_injectivity_under_P a, ← matrix_rat_cast_vec_mul, mulVec_mulVec, mulVec_mulVec, E.centralizer_idempotent_matrix_embedding.single_embedding_idempotent, mulVec_single_one, mulVec_single_one] at b
    exact (congrFun b i).symm
  exact ⟨_, nat_literal_bound.2 k, by rw [← e, ← Matrix.mul_assoc, ← k, matrix_map_rat_cast_mul, Matrix.mul_assoc]⟩
end equiv_data_structure_approximation_exponent_transfer
structure isomorphism_data_affine_map_intertwining (D₀ D : data_bundle_almost_complex_lattice_automorphic) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (ω : F →+* sq_matrix D.n ℚ) (ε : sq_matrix D₀.n F) (G : Matrix (Fin D₀.n) (Fin D.n) F) :
    Prop where
  exists_commute : ∀ c, c ∈ commutant_of_lie_element D ↔ ∃ x, ω x = c
  g : equiv_data_structure_approximation_exponent_transfer ε G
  c : ε ∈ compose_single D₀.L F
  i : G * map_int_poly_to_rat F ι = ε
  o : ∀ f, G * map_int_poly_to_rat F (ω f) = f • G
  l : intertwines_ad D.L D₀.L G
variable {D₀ D : data_bundle_almost_complex_lattice_automorphic} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ} {ω : F →+* sq_matrix D.n ℚ}
theorem exists_isomorphism_data (s₀ : irreducibility_and_nonzero D₀) (b : theta_functoriality D₀ D ι N X) (h : ∀ c, c ∈ commutant_of_lie_element D ↔ ∃ x, ω x = c) : ∃ ε G, isomorphism_data_affine_map_intertwining D₀ D ι ω ε G := by
  have c : ∀ f, ω f ∈ commutant_of_lie_element D := fun f => (h _).2 ⟨f, rfl⟩
  have u := (M_nonsingular (R := ℚ) D₀.mem).isUnit
  obtain ⟨M, hM⟩ : ∃ M, transpose_relation D₀.L ℚ * M = ιᵀ * transpose_relation D.L ℚ := ⟨_, mul_nonsing_inv_cancel_left _ _ u⟩
  obtain ⟨H, hH⟩ : ∃ H : Matrix _ _ F, ∀ f : F, (f • H).map (field_trace F) = M * ω f := ⟨of fun i j =>
    ((Algebra.traceForm ℚ F).toDual (traceForm_nondegenerate ℚ F)).symm ((entryAddMonoidHom ℚ i j).comp
      ((addMonoidHomMulLeft M).comp ω.toAddMonoidHom)).toRatLinearMap, fun f => Matrix.ext fun i j =>
      (congrArg (field_trace F) (mul_comm _ _)).trans (LinearMap.BilinForm.apply_toDual_symm_apply (hB := traceForm_nondegenerate ℚ F) _ f)⟩
  have ho : ∀ f, H * map_int_poly_to_rat F (ω f) = f • H := fun f => trace_injective_on_matrices fun g => by
    rw [← Matrix.smul_mul, map_matrix_mul_rational_right, smul_smul, hH, hH, map_mul, Matrix.mul_assoc]
  have iterated_power_tower_bounded_height_finiteness : ∀ A₀ A A₀' A', ι * A₀' = A' * ι → A₀'ᵀ * transpose_relation D₀.L ℚ = transpose_relation D₀.L ℚ * A₀ → A'ᵀ * transpose_relation D.L ℚ = transpose_relation D.L ℚ * A →
      (∀ f, ω f * A = A * ω f) → H * map_int_poly_to_rat F A = map_int_poly_to_rat F A₀ * H := fun A₀ A A₀' A' e e₀ e₁ k => trace_injective_on_matrices fun f => by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, map_matrix_mul_rational_right, map_matrix_mul_rational_left, hH, Matrix.mul_assoc, k, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← nonsing_inv_mul_cancel_left _ (M * A) u, ← Matrix.mul_assoc _ M, hM, Matrix.mul_assoc ιᵀ, ← e₁, ← Matrix.mul_assoc ιᵀ, ← transpose_mul, ← e,
      transpose_mul, Matrix.mul_assoc A₀'ᵀ, ← hM, ← Matrix.mul_assoc A₀'ᵀ, e₀, Matrix.mul_assoc _ A₀, nonsing_inv_mul_cancel_left _ _ u]
  have ha : ∀ x, H * map_int_poly_to_rat F (ad D.L ℚ (ι *ᵥ x)) = map_int_poly_to_rat F (ad D₀.L ℚ x) * H := fun x => iterated_power_tower_bounded_height_finiteness _ _ (-_) (-_)
    (by rw [Matrix.mul_neg, Matrix.neg_mul, b.2.2.1 x]) (by rw [transpose_neg, neg_mul, ad_transpose_anti_commute, neg_neg])
    (by rw [transpose_neg, neg_mul, ad_transpose_anti_commute, neg_neg]) fun f => c f _
  have hi : ∀ x, H *ᵥ p_adic_val F x = 0 → x = 0 := fun x e => eq_zero_of_mulVec_eq_zero (M_nonsingular D.mem) (dotProduct_eq_zero _ fun v =>
    transfer_data_structure_weight_decomposition_proximity.gen b (P := LinearMap.ker (dotProductBilin ℚ ℚ (transpose_relation D.L ℚ *ᵥ x))) (fun w m y => by
      obtain ⟨f, rfl⟩ := (h w).1 m
      have : (M * ω f) *ᵥ x = 0 := funext fun i => by
        simpa [← hH, mulVec, dotProduct, p_adic_val, mul_sum, mul_comm _ ((x _ : ℚ) : F), mul_left_comm f, pm, mul_comm (x _)] using
          congrArg (fun v => field_trace F (f * v i)) e
      refine (dotProduct_comm (transpose_relation D.L ℚ *ᵥ x) _).trans ?_
      rw [ mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, transpose_mul, Matrix.mul_assoc,
        (transfer_data_structure_weight_decomposition_proximity.e_is m).transpose_relation, ← Matrix.mul_assoc, ← hM, Matrix.mul_assoc, ← mulVec_mulVec, this, mulVec_zero, dotProduct_zero]) v)
  have i0 : H * map_int_poly_to_rat F ι ≠ 0 := fun e => (transfer_data_structure_weight_decomposition_proximity.p_is_nonunit s₀).ne' (by
    rw [← b.2.1, show ι = 0 from ext_iff_mulVec.2 fun x => (hi _ (by rw [← matrix_rat_cast_vec_mul, mulVec_mulVec, e, zero_mulVec])).trans (zero_mulVec _).symm,
      rank_zero])
  have h0 : H ≠ 0 := fun e => i0 (by rw [e, Matrix.zero_mul])
  have : ∀ a ∈ compose_single D₀.L ℚ, ∃ f : F, map_int_poly_to_rat F a * H = f • H := fun a m => by
    obtain ⟨w, m', e⟩ := transfer_data_structure_weight_decomposition_proximity.exists_omega_conjugation s₀ b (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 m)
    obtain ⟨f, rfl⟩ := (h w).1 m'
    exact ⟨f, (iterated_power_tower_bounded_height_finiteness _ _ _ _ e (transfer_data_structure_weight_decomposition_proximity.e_is (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 m)).transpose_relation (transfer_data_structure_weight_decomposition_proximity.e_is m').transpose_relation fun g => by rw [← map_mul, mul_comm, map_mul]).symm.trans (ho f)⟩
  choose! j hj using this
  obtain ⟨ε, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top, bounded_height_and_index_main_implication⟩ := E.centralizer_idempotent_matrix_embedding.P_idempotent s₀ j (smul_left_injective F h0 ((hj 1 (one_mem _)).symm.trans (by simp [matrix_map_rat_cast_one])))
    fun a p a' q => ⟨smul_left_injective F h0 ((hj _ (add_mem p q)).symm.trans (by
      rw [ofR_eq_algebra_map_matrix, map_add, Matrix.add_mul, ← ofR_eq_algebra_map_matrix, ← ofR_eq_algebra_map_matrix, hj a p, hj a' q]; exact (add_smul _ _ _).symm)),
      smul_left_injective F h0 ((hj _ (mul_mem p q)).symm.trans (by
        rw [matrix_map_rat_cast_mul, Matrix.mul_assoc, hj a' q, Matrix.mul_smul, hj a p, smul_smul, mul_comm]))⟩
  have fx : ε * H = H := by
    obtain ⟨t, a, b⟩ := matrix_submodule_membership_via_Q_linear_maps (X := ε) {
      carrier := {X | ∃ t : F, X * H = t • H ∧ X * ε = t • ε}
      add_mem' := fun ⟨t, a, b⟩ ⟨s, a', b'⟩ => ⟨t + s, by simp only [Matrix.add_mul, add_smul, a, b, a', b', and_self]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun f _ ⟨t, a, b⟩ => ⟨f * t, by simp only [Matrix.smul_mul, smul_smul, a, b, and_self]⟩ } fun φ =>
      have := mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 (linear_map_preserves_membership φ e1); ⟨_, hj _ this, eventually_property_c_at_top _ this⟩
    rw [a, smul_left_injective F g_inverse_lipschitz (b.symm.trans (e2.trans (one_smul F ε).symm)), one_smul]
  have c1 : H * map_int_poly_to_rat F ι ∈ compose_single D₀.L F := E.centralizer_idempotent_matrix_embedding.commute_with_ad_implies_centralizer fun x => by
    rw [Matrix.mul_assoc, ← matrix_map_rat_cast_mul, b.2.2.1, matrix_map_rat_cast_mul, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  obtain ⟨t, ht⟩ := bounded_height_and_index_main_implication _ c1
  rw [centralizer_elements_commute_under_action D₀.mem c1 e1, ← Matrix.mul_assoc, fx] at ht
  have t0 : t ≠ 0 := fun e => i0 (by rw [ht, e, zero_smul])
  have g1 : t⁻¹ • H * map_int_poly_to_rat F ι = ε := by rw [Matrix.smul_mul, ht, inv_smul_smul₀ t0]
  have g2 : ∀ f, t⁻¹ • H * map_int_poly_to_rat F (ω f) = f • t⁻¹ • H := fun f => by rw [Matrix.smul_mul, ho, smul_comm]
  have eta2_over_eta3_cubed : ε * t⁻¹ • H = t⁻¹ • H := by rw [Matrix.mul_smul, fx]
  have analytic_zeta_polynomial_dependence_result : ∀ x, t⁻¹ • H * map_int_poly_to_rat F (ad D.L ℚ (ι *ᵥ x)) = map_int_poly_to_rat F (ad D₀.L ℚ x) * t⁻¹ • H := fun x => by rw [Matrix.smul_mul, Matrix.mul_smul, ha]
  have integer_null_vector_existence_result : ∀ x, (t⁻¹ • H) *ᵥ p_adic_val F x = 0 → x = 0 := fun x e => hi x ((smul_eq_zero.1 ((smul_mulVec _ _ _).symm.trans e)).resolve_left
    (inv_ne_zero t0))
  generalize t⁻¹ • H = G at g1 g2 eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result
  let W : Submodule F (vec_2 D.n F) := LinearMap.eqLocus (mulLinearMap F G ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L F)
    ((mulLinearMap F).flip G ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D₀.L F ∘ₗ G.mulVecLin)
  refine ⟨ε, G, h, ⟨eta2_over_eta3_cubed, integer_null_vector_existence_result, fun w => gcd_in_span_bound (W :=
    { carrier := {w | ∃ x, G *ᵥ p_adic_val F x = ε *ᵥ w}
      add_mem' := fun ⟨x, a⟩ ⟨y, a'⟩ => ⟨x + y, by rw [mulVec_add, ← a, ← a', ← mulVec_add]; exact congrArg _ (funext fun _ => Rat.cast_add _ _)⟩
      zero_mem' := ⟨0, by simp [show p_adic_val F (0 : vec_2 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero]⟩
      smul_mem' := fun f w ⟨x, a⟩ => ⟨ω f *ᵥ x, by rw [← matrix_rat_cast_vec_mul, mulVec_mulVec, g2, smul_mulVec, a, mulVec_smul]⟩ }) fun φ =>
    ⟨ι *ᵥ (φ ∘ w), by rw [← matrix_rat_cast_vec_mul, mulVec_mulVec, g1]; rfl⟩⟩, e1, g1, g2, fun x => gcd_in_span_bound (W := W) fun φ => transfer_data_structure_weight_decomposition_proximity.gen b
      (P := (W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ F).compLeft _)) (fun w m y => ?_) (φ ∘ x)⟩
  obtain ⟨f, rfl⟩ := (h w).1 m
  change G * ad D.L F (p_adic_val F _) = ad D₀.L F (G *ᵥ p_adic_val F _) * G
  rw [ad_commutes_with_cast, (transfer_data_structure_weight_decomposition_proximity.e_is m).ad, matrix_map_rat_cast_mul, ← Matrix.mul_assoc, g2, Matrix.smul_mul, analytic_zeta_polynomial_dependence_result, ← matrix_rat_cast_vec_mul, ← matrix_rat_cast_vec_mul, mulVec_mulVec, mulVec_mulVec, g2,
    Matrix.smul_mul, g1, smul_mulVec, ad_smul_linear_bilinear_symplectic_bounds, ad_embed_eq_mapMatrix e1, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 e1, Matrix.smul_mul, Matrix.mul_assoc, eta2_over_eta3_cubed, ad_commutes_with_cast]
variable {ε : sq_matrix D₀.n F} {G : Matrix (Fin D₀.n) (Fin D.n) F} (g : isomorphism_data_affine_map_intertwining D₀ D ι ω ε G)
include g
theorem isomorphism_data_affine_map_intertwining.span_implies (x) : ε *ᵥ G *ᵥ x = G *ᵥ x := by rw [mulVec_mulVec, g.g.fix]
theorem isomorphism_data_affine_map_intertwining.alternating_bilinear_form_siegel_parabolic_covering (f) : (f • 1, ω f) ∈ respects_quadratic_scaling G := nat_literal_bound.2 ((g.o f).trans (by simp))
theorem isomorphism_data_affine_map_intertwining.transpose_relation : transpose_relation D.L ℚ = theta_specialization G (transpose_relation D₀.L ℚ) := Matrix.ext fun i j => by
  have k := fun i => (nat_literal_bound (A := ad D₀.L F (G *ᵥ Pi.single i 1))).2 (by rw [← g.l, ← ad_commutes_with_cast, E.centralizer_idempotent_matrix_embedding.single_embedding_idempotent])
  have := g.g.transpose_2 (product_le_pow_sum (k i) (k j))
  rw [← ad_trace_bilinear_form, mul_assoc, ← mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 g.c, ← ad_embed_eq_mapMatrix g.c, g.span_implies, ← ad_trace_bilinear_form, ← vecMul_transpose G (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec] at this
  rw [theta_specialization, show map_int_poly_to_rat F (almost_complex_lattice_automorphic.transpose_relation D₀.L ℚ) = almost_complex_lattice_automorphic.transpose_relation D₀.L F from Matrix.ext fun _ _ => Rat.cast_intCast _]
  simpa using this
variable (b : theta_functoriality D₀ D ι N X)
include b
theorem isomorphism_data_affine_map_intertwining.iterated_power_tower_bounded_height_finiteness {t₀ t} (e : t * ι = ι * t₀) (c : ∀ w ∈ commutant_of_lie_element D, w * t = t * w) (c₀ : ∀ w ∈ commutant_of_lie_element D₀, w * t₀ = t₀ * w) :
    (map_int_poly_to_rat F t₀, t) ∈ respects_quadratic_scaling G ∧ Commute (map_int_poly_to_rat F t₀) ε := by
  have k : Commute (map_int_poly_to_rat F t₀) ε := matrix_submodule_membership_via_Q_linear_maps (LinearMap.eqLocus (.mulLeft F (map_int_poly_to_rat F t₀)) (.mulRight F (map_int_poly_to_rat F t₀))) fun φ =>
    Commute.map (c₀ _ (linear_map_preserves_membership φ g.c)).symm (to_rat_alg_hom F)
  obtain ⟨t', h⟩ := g.g.ex k
  refine ⟨transfer_data_structure_weight_decomposition_proximity.is_lift_unique b (fun w m => ?_) c (g.g.P_cast_injective_on_matrices ?_) ▸ h, k⟩
  · obtain ⟨f, rfl⟩ := (g.exists_commute w).1 m
    exact g.g.mapped_G_satisfies_condition (g.alternating_bilinear_form_siegel_parabolic_covering f) h ((Commute.one_left _).smul_left f)
  · rw [e, matrix_map_rat_cast_mul, matrix_map_rat_cast_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, nat_literal_bound.1 h, Matrix.mul_assoc, g.i, k.eq]
variable (s₀ : irreducibility_and_nonzero D₀)
include s₀
theorem isomorphism_data_affine_map_intertwining.snd_2 {c} (m : c ∈ commutant_of_lie_element D₀) : ∃ f, ι * c = ω f * ι ∧ ε * map_int_poly_to_rat F c = f • ε := by
  obtain ⟨w, m', e⟩ := transfer_data_structure_weight_decomposition_proximity.exists_omega_conjugation s₀ b m
  obtain ⟨f, rfl⟩ := (g.exists_commute w).1 m'
  exact ⟨f, e, by rw [← g.i, Matrix.mul_assoc, ← matrix_map_rat_cast_mul, e, matrix_map_rat_cast_mul, ← Matrix.mul_assoc, g.o, Matrix.smul_mul]⟩
theorem isomorphism_data_affine_map_intertwining.perm_from_sum_elim (s : irreducibility_and_nonzero D) : (D₀.n : ℚ) • ε.map (field_trace F) = (D.n : ℚ) • 1 := sub_eq_zero.1 (E.centralizer_idempotent_matrix_embedding.Q_to_B s₀ (sub_mem
    (Subalgebra.smul_mem _ (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 (linear_map_preserves_membership _ g.c)) _) (Subalgebra.smul_mem _ (one_mem _) _)) fun c m => by
  obtain ⟨f, e, k⟩ := g.snd_2 b s₀ (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 m)
  have t := transfer_data_structure_weight_decomposition_proximity.trace_scaling_relation s₀ s b (A₀ := map_to_real_x c) (A := map_to_real_x (ω f)) (by rw [← rat_det_mul, ← e, rat_det_mul]) fun P p => p.special_perm_commutes_with_product (transfer_data_structure_weight_decomposition_proximity.root_of_unity_in_span_implies_property ((g.exists_commute _).2 ⟨f, rfl⟩))
  have q : ∀ {n} (A : sq_matrix n ℚ), (map_to_real_x A).trace = A.trace := fun A => (AddMonoidHom.map_trace (Rat.castHom ℝ) A).symm
  rw [q, q, g.g.transpose_2 (g.alternating_bilinear_form_siegel_parabolic_covering f), smul_mul_assoc, one_mul, ← k, AddMonoidHom.map_trace (field_trace F), map_matrix_mul_rational_right] at t
  rw [sub_mul, trace_sub, smul_mul_assoc, smul_mul_assoc, one_mul, trace_smul, trace_smul, sub_eq_zero]
  exact_mod_cast t)

end almost_complex_lattice_automorphic.descent_approximation_framework.affine_map_intertwining
