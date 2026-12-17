import Proofs.lie_algebra_structure
import Proofs.lie_algebra_intertwining
import Proofs.lie_algebra_ad_stability

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.LT.M
open Matrix Complex almost_complex_lattice_automorphic.Lie almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Top almost_complex_lattice_automorphic.Top.U
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n r : ℕ} {L : structure_alt_jac n} {J : vec_2 n ℝ} {E : filtration_structure_filtration_weight_decomposition} {ι : Type} [Fintype ι] [DecidableEq ι] {x y : vec_2 n ℂ}

theorem trace_nonneg_from_posdef {Q A B : sq_matrix n ℝ} (h : Q.PosDef) (e : Aᵀ * Q = -(Q * B)) (z : A ≠ 0) : (A * B).trace < 0 := by
  obtain ⟨P, P', -, i, rfl, -⟩ := q_selfadjoint_factorization h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have t : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have b : P' * B * P = -(P' * A * P)ᵀ := by
    rw [transpose_mul, transpose_mul, ← mul_one (Aᵀ * _), ← i', ← mul_assoc _ P', mul_assoc Aᵀ, e, neg_mul, mul_neg, neg_neg,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, t, one_mul]
  have m0 : P' * A * P ≠ 0 := fun e => z (by
    rw [← one_mul A, ← mul_one A, ← i, mul_assoc, ← mul_assoc A, ← mul_assoc P', ← mul_assoc P', e, zero_mul, mul_zero])
  rw [← mul_one (A * B), ← mul_one A, ← i, ← mul_assoc _ P P', trace_mul_comm,
    show P' * (A * (P * P') * B * P) = P' * A * P * (P' * B * P) by simp only [mul_assoc], b, mul_neg, trace_neg, neg_lt_zero]
  exact (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun e =>
    m0 (trace_mul_conjTranspose_self_eq_zero_iff.1 e)
theorem cartan_element_in_center (c : ad L ℝ J ^ 3 = -ad L ℝ J) (β : LinearMap.BilinForm ℝ (vec_2 n ℝ)) (s : ∀ u v, β u v = β v u)
    (i : ∀ x u v, β (ad L ℝ x *ᵥ u) v = -β u (ad L ℝ x *ᵥ v)) (p : ∀ u ≠ 0, 0 < -β u (left_mult_conjugation L J *ᵥ u))
    (z : ∀ x, ad L ℝ x = 0 → x = 0) : J ∈ special_mu_set L := by
  obtain ⟨B, rfl⟩ := toBilin'.surjective β
  simp only [toBilin'_apply'] at s i p
  have a : ∀ x, (ad L ℝ x)ᵀ * B = -(B * ad L ℝ x) := fun x => matrix_bilinear_form_injective fun u v => by
    rw [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, i, neg_mulVec, dotProduct_neg, mulVec_mulVec]
  have k : ∀ B : sq_matrix n ℝ, Bᵀ = B → (ad L ℝ J)ᵀ * B = -(B * ad L ℝ J) → (-(B * left_mult_conjugation L J)).IsHermitian := fun B s a => by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_mul, s, left_mult_conjugation, two_smul, pow_two]
    simp only [transpose_add, transpose_mul, transpose_one]
    linear_combination (norm := noncomm_ring) a * ad L ℝ J + a * ad L ℝ J - (ad L ℝ J)ᵀ * a - (ad L ℝ J)ᵀ * a
  have q : (-(B * left_mult_conjugation L J)).PosDef := .of_dotProduct_mulVec_pos (k B (matrix_bilinear_form_injective fun u v => by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, s]) (a J)) fun u d => by
      rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec]; exact p u d
  refine ⟨c, .of_dotProduct_mulVec_pos (k _ ad_trace_form_symmetric (ad_transpose_anti_commute J)) fun u d => ?_⟩
  rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, ad_trace_bilinear_form, neg_pos]
  refine trace_nonneg_from_posdef (B := ad L ℝ (left_mult_conjugation L J *ᵥ u)) q ?_ (mt (z u) d)
  rw [mul_neg, ← mul_assoc, a, neg_mul, neg_mul, mul_assoc, mul_assoc, left_mult_matrix_is_invertible c, mulVec_mulVec, left_mult_involution c, one_mulVec]

namespace structure_lt_m
variable (R : structure_lt_m L J E ι) (σ : ℂ ≃+* ℂ)
def filter_add_step : vec_2 n ℂ →ₗ[ℂ] Matrix ι ι ℂ := Fintype.linearCombination ℂ fun k => (R.ρ (Pi.single k 1)).map σ
theorem poly_from_coeffs_expand (x) : R.filter_add_step σ x = (R.ρ (σ.symm ∘ x)).map σ := by
  simp only [coefficient_map_commutes R.ρ σ (_ ∘ _), Function.comp_apply, RingEquiv.apply_symm_apply]; rfl
theorem respects_commutator (x y) : R.filter_add_step σ (ad L ℂ x *ᵥ y) = R.filter_add_step σ x * R.filter_add_step σ y - R.filter_add_step σ y * R.filter_add_step σ x := by
  simp only [poly_from_coeffs_expand, star_commutes_with_ad_mul_vec, R.lie, Matrix.map_sub _ (map_sub σ), Matrix.map_mul]
theorem injectivity_sigma_map_injectivity (K : normal_basis_data E) (z : ∀ t, R.filter_add_step (K.s t) x = 0) : x = 0 := R.inj x fun σ => Matrix.ext fun p q => by
  obtain ⟨t, a⟩ := K.block_to_move_alt σ.symm
  have : R.filter_add_step σ.symm = R.filter_add_step (K.s t) := by
    rw [filter_add_step, filter_add_step]; congr; ext k p q; exact a _ (R.matrix_eq_entrywise k p q)
  exact σ.symm.map_eq_zero_iff.1 (congrFun₂ ((R.poly_from_coeffs_expand σ.symm x).symm.trans ((LinearMap.congr_fun this x).trans (z t))) p q)
theorem sc_from_ack (x p q) : R.h p * R.ρ (star x) p q = -star (R.ρ x q p) * R.h q := by
  have := congrFun₂ (R.ad_L_anticommutes_with x) p q
  rw [Matrix.add_apply, mul_diagonal, diagonal_mul, conjTranspose_apply, Matrix.zero_apply] at this
  linear_combination this
theorem star_conjugate_identity (cm : matrix_entrywise_bounded_analytic E) (u : vec_2 n ℝ) (p q) : σ (R.h p) * R.filter_add_step σ (unit_conjugate u) p q = -star (R.filter_add_step σ (unit_conjugate u) q p) * σ (R.h q) := by
  have a := fun k => congrArg σ (R.sc_from_ack (Pi.single k 1) p q)
  simp only [Pi.star_single, star_one, map_mul, map_neg, (cm.2.2 σ _ (R.matrix_eq_entrywise _ _ _)).2] at a
  simp only [filter_add_step, Fintype.linearCombination_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, star_sum, star_mul',
    Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul, show ∀ k, star (unit_conjugate u k) = unit_conjugate u k from congrFun (star_of_real_is_self u)]
  exact Finset.sum_congr rfl fun k _ => by linear_combination unit_conjugate u k * a k
variable {σ} in
theorem computable_snd_snd_triple {d : ι → ℂ} (a : (2 : ℂ) • (R.ρ (σ.symm ∘ unit_conjugate J)).map σ = diagonal d) : R.filter_add_step σ (unit_conjugate J) = diagonal (fun p => d p / 2) ∧
    R.ρ (σ.symm ∘ unit_conjugate J) = diagonal fun p => σ.symm (d p / 2) := by
  have : (R.ρ (σ.symm ∘ unit_conjugate J)).map σ = diagonal fun p => d p / 2 := by
    rw [← inv_smul_smul₀ (two_ne_zero' ℂ) (Matrix.map _ _), a, ← diagonal_smul]
    exact congrArg _ (funext fun p => (div_eq_inv_mul _ _).symm)
  exact ⟨(R.poly_from_coeffs_expand σ _).trans this, by
    rw [← diagonal_map (map_zero σ.symm), ← this]; exact Matrix.ext fun p q => (σ.symm_apply_apply _).symm⟩
theorem h_nonzero (p) : R.h p ≠ 0 := fun z => by
  obtain ⟨_, _, _, -, a, -⟩ := R.eigenvalue_equation_for_P_e (RingEquiv.refl ℂ)
  simpa [z] using (a p).2
include R in
theorem scaled_y0 (cm : matrix_entrywise_bounded_analytic E) (z : ∀ x, ad L ℝ x = 0 → x = 0) : J ∈ special_mu_set L := by
  have := cm.1
  obtain ⟨K⟩ := nonempty_finite_dim_rational_structure E
  choose a η ε _ b c using fun t => R.eigenvalue_equation_for_P_e (K.s t)
  obtain ⟨T, hT⟩ : ∃ T : Fin K.d → vec_2 n ℝ →ₗ[ℝ] Matrix ι ι ℂ, ∀ t u, T t u = R.filter_add_step (K.s t) (unit_conjugate u) :=
    ⟨fun t => (R.filter_add_step (K.s t)).restrictScalars ℝ ∘ₗ ofRealAm.toLinearMap.compLeft _, fun _ _ => rfl⟩
  have l : ∀ t u v, T t (ad L ℝ u *ᵥ v) = T t u * T t v - T t v * T t u := fun t u v => by
    rw [hT, hT, hT, mat_vec_mul_commutes_real_embedding, ← ad_complex_lifts_real, respects_commutator]
  have j : ∀ t u p q, T t (ad L ℝ J *ᵥ u) p q = I * (ε t p - ε t q) / 2 * T t u p q := fun t u p q => by
    rw [l, hT t J, (R.computable_snd_snd_triple (c t)).1, Matrix.sub_apply, diagonal_mul, mul_diagonal]; ring
  have i : ∀ u, (∀ t, T t u = 0) → u = 0 := fun u k => funext fun l =>
    ofReal_eq_zero.1 (congrFun (R.injectivity_sigma_map_injectivity K fun t => (hT t u).symm.trans (k t)) l)
  have s : ∀ t p, (ε t p : ℂ) ^ 2 = 1 := fun t p => by rcases (b t p).1 with q | q <;> simp [q]
  refine cartan_element_in_center (ext_iff_mulVec.2 fun u => sub_eq_zero.1 (i _ fun t => Matrix.ext fun p q => ?_))
    (∑ t, ((LinearMap.mul ℝ _).compl₁₂ (T t) (T t)).compr₂ (reLm ∘ₗ traceLinearMap ι ℝ ℂ)) ?_ ?_ (fun u d => ?_) z
  · simp only [pow_three, ← mulVec_mulVec, neg_mulVec, sub_neg_eq_add, map_add, Matrix.add_apply, j, Matrix.zero_apply]
    linear_combination T t u p q * I * ((ε t p - ε t q : ℂ) ^ 3 * I_mul_I - (ε t p - 3 * ε t q : ℂ) * s t p +
      (ε t q - 3 * ε t p : ℂ) * s t q) / 8
  all_goals simp only [LinearMap.sum_apply, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    LinearMap.comp_apply, traceLinearMap_apply, reLm_coe, ← Finset.sum_neg_distrib]
  · exact fun u v => Finset.sum_congr rfl fun t _ => by rw [trace_mul_comm]
  · exact fun w u v => Finset.sum_congr rfl fun t _ => by
      rw [l, l, ← neg_re, sub_mul, mul_sub, trace_sub, trace_sub, neg_sub, mul_assoc, trace_mul_comm, mul_assoc, mul_assoc]
  have k := fun t => weighted_trace_inequality (X := T t u) (Y := T t (left_mult_conjugation L J *ᵥ u)) (fun p => (b t p).2) fun p q => by
    have w := R.star_conjugate_identity (K.s t) cm u p q
    have v : ∀ p, ((K.s t (R.h p)).re : ℂ) = K.s t (R.h p) := fun p =>
      conj_eq_iff_re.1 ((cm.2.2 _ _ (R.hm p).1).2.symm.trans (congrArg _ (R.hm p).2))
    simp only [left_mult_conjugation, two_smul, pow_two, add_mulVec, one_mulVec, ← mulVec_mulVec, map_add, Matrix.add_apply, j, ofReal_mul, v]
    rw [← hT] at w
    linear_combination η t * ε t q * w + η t * K.s t (R.h p) * T t u p q * (ε t p * (ε t p - ε t q : ℂ) ^ 2 * I_mul_I -
      (ε t p - 2 * ε t q : ℂ) * s t p - ε t p * s t q) / 2
  obtain ⟨t, m⟩ := not_forall.1 (mt (i u) d)
  exact Finset.sum_pos' (fun t _ => (k t).1) ⟨t, Finset.mem_univ t, (k t).2 m⟩

def is_pull_family : Submodule ℂ (vec_2 n ℂ) where
  carrier := {x | ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ E, star a = a → σ a = a) ∨ R.ρ (σ ∘ x) = 0}
  add_mem' {x y} a b σ := (a σ).elim .inl fun u => (b σ).imp_right fun v => by
    rw [show σ ∘ (x + y) = σ ∘ x + σ ∘ y from funext fun _ => map_add σ _ _, map_add, u, v, add_zero]
  zero_mem' σ := .inr (by rw [Q_times_opaque_zero_le_J, map_zero])
  smul_mem' c x a σ := (a σ).imp_right fun u => by rw [star_commutes_with_smul, map_smul, u, smul_zero]
variable {R}
theorem ad_preserves_special_submodule (a : x ∈ R.is_pull_family) (y) : ad L ℂ y *ᵥ x ∈ R.is_pull_family := fun σ => (a σ).imp_right fun u => by
  rw [star_commutes_with_ad_mul_vec, R.lie, u, mul_zero, zero_mul, sub_zero]
theorem star_preserves_special_submodule (a : x ∈ R.is_pull_family) : star x ∈ R.is_pull_family := fun σ => (a (starRingAut.trans σ)).imp_left fun u b m s =>
  (congrArg σ s).symm.trans (u b m s)
theorem rho_injective_on_special_submodule (cm : matrix_entrywise_bounded_analytic E) (a : x ∈ R.is_pull_family) (b : y ∈ R.is_pull_family) (e : R.ρ x = R.ρ y) : x = y := by
  have k : ∀ (σ : ℂ ≃+* ℂ) w, (∀ a ∈ E, σ a = a) → R.ρ w = 0 → R.ρ (σ ∘ w) = 0 := fun σ w f z => by
    rw [← Matrix.map_zero σ (map_zero σ), ← z, coefficient_map_commutes, rho_linear_decomposition]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (Matrix.ext fun p q => (f _ (R.matrix_eq_entrywise k p q)).symm)
  have s := fun a m => (cm.2.2 starRingAut a m).1
  rw [← sub_eq_zero, ← map_sub] at e
  refine sub_eq_zero.1 (R.inj _ fun σ => (sub_mem a b σ).elim (fun f => (cone_element_scaling_dichotomy s f).elim (fun f => k σ _ f e) fun f => ?_) id)
  refine (congrArg R.ρ (funext fun _ => congrArg σ (star_star _).symm)).trans (k (starRingAut.trans σ) (star (x - y))
    (fun a m => (f _ (s a m)).trans (star_star a)) (Matrix.ext fun p q => mul_left_cancel₀ (R.h_nonzero p) ?_))
  rw [R.sc_from_ack, e]; simp
theorem sigma_action_trichotomy (cm : matrix_entrywise_bounded_analytic E) (a : x ∈ R.is_pull_family) (m : ∀ k, x k ∈ E) : σ ∘ x = x ∨ σ ∘ x = star x ∨ R.ρ (σ ∘ x) = 0 :=
  or_assoc.1 ((a σ).imp_left fun f => (cone_element_scaling_dichotomy (fun a m => (cm.2.2 starRingAut a m).1) f).imp (fun f => funext fun k => f _ (m k))
    fun f => funext fun k => f _ (m k))
end structure_lt_m
open almost_complex_lattice_automorphic.LT.M.structure_lt_m

theorem ad_product_in_E (a : ∀ k, x k ∈ E) (b : ∀ k, y k ∈ E) (i) : (ad L ℂ x *ᵥ y) i ∈ E :=
  show ∑ k, ad L ℂ x i k * y k ∈ E from sum_mem fun l _ => mul_mem (by
    rw [ad, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (a k) (intCast_mem E _)) (b l)
theorem cartan_matrix_property : finite_type_cartan_matrix (CartanMatrix.A r) := ⟨fun i => by simp [CartanMatrix.A], fun i j d => by
  simp only [CartanMatrix.A, of_apply, if_neg d]; split_ifs <;> omega, ⟨1, fun _ => one_pos, by simpa using cartan_matrix_positive_definite⟩, cartan_graph_connected⟩
theorem structure_lt_m.linear_form_in_ideal (R : structure_lt_m L J E (Fin (r + 1))) (cm : matrix_entrywise_bounded_analytic E) (height_zero_real : 0 < r)
    (surjectivity_alpha : ∀ p q, p ≠ q → ∃ x : vec_2 n ℂ, (∀ k, x k ∈ E) ∧ R.ρ x = single p q 1 ∧ x ∈ R.is_pull_family)
    (scaled_sum_in_span : ∀ W : Submodule ℂ (vec_2 n ℂ), (∀ σ : ℂ ≃+* ℂ, ∀ x ∈ R.is_pull_family, σ ∘ x ∈ W) → ∀ x, x ∈ W) :
    ∃ P : root_data_structure L J E (CartanMatrix.A r) ⊤, P.normalization_structure ∧ ∀ i, R.ρ (P.e i) = single i.castSucc i.succ 1 ∧ P.e i ∈ R.is_pull_family := by
  choose e e1 e2 g_inverse_lipschitz using fun i : Fin r => surjectivity_alpha _ _ i.castSucc_lt_succ.ne
  choose f f1 f2 l_fixes_vector_c using fun i : Fin r => surjectivity_alpha _ _ i.castSucc_lt_succ.ne'
  choose a η ε _ b c using R.eigenvalue_equation_for_P_e
  have : ∀ σ (i : Fin r), ∃ m : ℤ, (ε σ i.castSucc - ε σ i.succ : ℂ) = 2 * m := fun σ i => by
    rcases (b σ i.castSucc).1 with u | u <;> rcases (b σ i.succ).1 with v | v <;> rw [u, v]
    exacts [⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨0, by norm_num⟩]
  choose μ hμ using this
  have h : ∀ i, R.ρ (ad L ℂ (e i) *ᵥ f i) = _ := fun i => by rw [R.lie, e2, f2, commutator_of_elementary_equals_diagonal]
  have s : ∀ i, star (e i) = (-R.h i.castSucc / R.h i.succ) • f i := fun i => rho_injective_on_special_submodule cm (star_preserves_special_submodule (g_inverse_lipschitz i)) (R.is_pull_family.smul_mem _ (l_fixes_vector_c i))
    (Matrix.ext fun p q => mul_left_cancel₀ (R.h_nonzero p) (by
      rw [R.sc_from_ack, map_smul, e2, f2, Matrix.smul_apply, single_apply, single_apply, if_congr and_comm rfl rfl]
      split_ifs with d
      · rw [← d.1, ← d.2, smul_eq_mul, mul_one, mul_div_cancel₀ _ (R.h_nonzero _), star_one, neg_one_mul]
      · simp))
  have z : ∀ {w y}, R.ρ w = 0 → y ∈ R.is_pull_family → ad L ℂ w *ᵥ y = 0 := fun u v =>
    rho_injective_on_special_submodule cm (ad_preserves_special_submodule v _) (zero_mem _) (by rw [R.lie, u, mul_zero, zero_mul, sub_zero, map_zero])
  refine ⟨⟨e, f, _, μ, ⟨cartan_matrix_property, height_zero_real⟩, fun i => ⟨fun q => ?_, fun k => ⟨e1 i k, f1 i k⟩, s i⟩, fun i j => ⟨rho_injective_on_special_submodule cm (ad_preserves_special_submodule (g_inverse_lipschitz i) _)
    (zsmul_mem (g_inverse_lipschitz i) _) ?_, fun d => rho_injective_on_special_submodule cm (ad_preserves_special_submodule (l_fixes_vector_c j) _) (zero_mem _) ?_⟩, fun σ i => ?_, fun σ i j =>
    rho_injective_on_special_submodule cm (ad_preserves_special_submodule (ad_preserves_special_submodule (l_fixes_vector_c j) _) _) (zero_mem _) ?_, ⟨⟨fun _ _ _ _ => span_rational_characterization.2 fun _ => trivial, fun _ _ =>
    span_rational_characterization.2 fun _ => trivial⟩, fun W ⟨w, w'⟩ x _ => scaled_sum_in_span W (fun σ x m => ?_) x⟩, fun W w w' σ i j => ?_⟩, fun σ =>
    or_iff_not_imp_left.2 fun q i j => ⟨z ((g_inverse_lipschitz i σ).resolve_left q) (g_inverse_lipschitz j), z ((g_inverse_lipschitz i σ).resolve_left q) (l_fixes_vector_c j)⟩,
    fun i => ⟨e2 i, g_inverse_lipschitz i⟩⟩
  · simpa [q] using congrFun₂ (e2 i) i.castSucc i.succ
  · rw [commutator_x, commutator_x, R.lie, h, map_zsmul, e2, diagonal_single_commutator, ← Int.cast_sub, root_vector_gives_cartan_entry, Int.cast_smul_eq_zsmul]
  · rw [commutator_x, R.lie, e2, f2, single_mul_single_of_ne _ _ _ _ ((Fin.succ_injective _).ne d),
      single_mul_single_of_ne _ _ _ _ ((Fin.castSucc_injective _).ne d.symm), sub_zero, map_zero]
  · have := rho_injective_on_special_submodule cm (ad_preserves_special_submodule (g_inverse_lipschitz i) (σ.symm ∘ unit_conjugate J)) (R.is_pull_family.smul_mem (σ.symm (I * μ σ i)) (g_inverse_lipschitz i)) (by
      rw [R.lie, (R.computable_snd_snd_triple (c σ)).2, map_smul, e2, diagonal_single_commutator, ← map_sub]
      congr 2; linear_combination I / 2 * hμ σ i)
    simpa only [star_commutes_with_ad_mul_vec, star_left_inverse, star_commutes_with_smul, RingEquiv.apply_symm_apply, commutator_x] using congrArg (σ ∘ ·) this
  · rw [commutator_x, commutator_x, commutator_x, R.lie, h, map_zero]
    ext p q
    rw [Matrix.sub_apply, mul_diagonal, diagonal_mul, mul_comm, ← sub_mul, Matrix.zero_apply]
    refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun d => ?_)
    replace d : p ≠ q := fun u => d (by rw [u, sub_self])
    rcases sigma_action_trichotomy σ cm (ad_preserves_special_submodule (l_fixes_vector_c i) (e i)) (ad_product_in_E (e1 i) (f1 i)) with u | u | u
    · rw [u, h, diagonal_apply_ne _ d]
    · exact mul_left_cancel₀ (R.h_nonzero p) (by rw [u, R.sc_from_ack, h, diagonal_apply_ne _ d.symm, star_zero, neg_zero, zero_mul, mul_zero])
    · rw [u, Matrix.zero_apply]
  · let V : Submodule ℂ (vec_2 n ℂ) := ⟨⟨⟨{x | σ ∘ x ∈ W}, fun u v => (congrArg (· ∈ W) (funext fun _ => map_add σ _ _)).mpr
      (add_mem u v)⟩, (congrArg (· ∈ W) (Q_times_opaque_zero_le_J σ)).mpr (zero_mem W)⟩, fun c x u => (congrArg (· ∈ W) (star_commutes_with_smul σ x c)).mpr (W.smul_mem _ u)⟩
    obtain ⟨y, u, v⟩ := trace_zero_matrix_membership ((V ⊓ R.is_pull_family).map R.ρ) (by
      rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
      exact ⟨_, ⟨(congrArg (· ∈ W) (star_commutes_with_ad_mul_vec σ x y)).mpr (w _ u.1 _ v.1), ad_preserves_special_submodule v.2 x⟩, R.lie x y⟩) (fun i => ⟨⟨_, ⟨w' σ i, g_inverse_lipschitz i⟩, e2 i⟩,
      _, ⟨(V.smul_mem_iff (div_ne_zero (neg_ne_zero.2 (R.h_nonzero _)) (R.h_nonzero _))).1 ((congrArg (· ∈ V) (s i)).mp
        (w' (starRingAut.trans σ) i)), l_fixes_vector_c i⟩, f2 i⟩) (R.tr x)
    exact rho_injective_on_special_submodule cm u.2 m v ▸ u.1
  · rcases sigma_action_trichotomy σ cm (g_inverse_lipschitz i) (e1 i) with u | u | u
    exacts [u.symm ▸ w _ (w' i).1 _ (w' j).1, (u.trans (s i)).symm ▸ w _ (W.smul_mem _ (w' i).2) _ (w' j).1,
      (congrArg (· ∈ W) (z u (g_inverse_lipschitz j))).mpr (zero_mem W)]

theorem structure_lt_m.support_image (R : structure_lt_m L J E ι) {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Nonempty κ]
    (o : τ ≃ ι × κ) : Nonempty (structure_lt_m L J E τ) := by
  obtain ⟨Φ, a, b, c⟩ := nsmul_2 (E := E) o
  refine ⟨⟨Φ.toLinearMap ∘ₗ R.ρ, fun j => R.h (o j).1, fun x y => (congrArg Φ (R.lie x y)).trans (by
    rw [map_sub, map_mul, map_mul]; rfl), fun x => (c _).1 (R.tr x), fun k => (c _).2.2.2 (R.matrix_eq_entrywise k), fun p => R.hm _, fun x => ?_,
    fun x z => R.inj x fun σ => a _ (z σ), fun σ => ?_⟩⟩
  · have := congrArg Φ (R.ad_L_anticommutes_with x)
    rwa [map_add, map_mul, map_mul, map_zero, b, (c _).2.1] at this
  · obtain ⟨a, η, ε, u, v, w⟩ := R.eigenvalue_equation_for_P_e σ
    have := congrArg Φ w
    rw [map_smul, b, (c _).2.2.1] at this
    exact ⟨a, η, fun j => ε (o j).1, u, fun j => v _, this⟩

theorem structure_lt_m.trace_zero_sl2_subalgebra {D : data_bundle_almost_complex_lattice_automorphic} (R : structure_lt_m D.L D.y₀ E (Fin (r + 1))) (cm : matrix_entrywise_bounded_analytic E) (height_zero_real : 0 < r) (z : D.y₀ ≠ 0) :
    ∃ (D' : data_bundle_almost_complex_lattice_automorphic) (α : Matrix (Fin D'.n) (Fin D.n) ℚ), morphism_data_spectral_diophantine_framework D D' α 0 ∧ D'.y₀ = map_to_real_x α *ᵥ D.y₀ ∧ Function.Injective α.mulVec ∧
      ∃ P : root_data_structure D'.L D'.y₀ E (CartanMatrix.A r) ⊤, (P.normalization_structure ∧ ∃ σ, P.μ σ ≠ 0) ∧ ∃ R' : structure_lt_m D'.L D'.y₀ E (Fin (r + 1)),
        R'.h = R.h ∧ (∀ x, R'.ρ (map_int_poly_to_rat ℂ α *ᵥ x) = R.ρ x) ∧ (∀ N ∈ M.trace_zero_sl2_subalgebra E R.h, ∃ x, R'.ρ (p_adic_val ℂ x) = N) ∧
          ∀ i, R'.ρ (P.e i) = single i.castSucc i.succ 1 ∧ P.e i ∈ R'.is_pull_family := by
  have := cm.1
  obtain ⟨K⟩ := nonempty_finite_dim_rational_structure E
  obtain ⟨n, L, e, he⟩ := energy_vector (M.trace_zero_sl2_subalgebra E R.h)
  have v1 : ∀ {n} (k : Fin n), p_adic_val ℂ (Pi.single k 1) = Pi.single k 1 := fun k => funext fun j => by
    simp [p_adic_val, Pi.single_apply, apply_ite]
  let g : vec_2 D.n ℚ →ₗ[ℚ] M.trace_zero_sl2_subalgebra E R.h := (R.ρ.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℂ).compLeft _).codRestrict
    (M.trace_zero_sl2_subalgebra E R.h).toSubmodule fun x => show R.ρ (p_adic_val ℂ x) ∈ M.trace_zero_sl2_subalgebra E R.h from ⟨fun p q => by
      rw [rho_linear_decomposition, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem E _) (R.matrix_eq_entrywise k p q), R.tr _,
      (congrArg (fun w => _ + _ * R.ρ w) (funext fun k => (star_ratCast (x k)).symm)).trans (R.ad_L_anticommutes_with (p_adic_val ℂ x))⟩
  have g1 : ∀ x, (g x).1 = R.ρ (p_adic_val ℂ x) := fun _ => rfl
  obtain ⟨α, a⟩ : ∃ α : Matrix (Fin n) (Fin D.n) ℚ, ∀ x, α *ᵥ x = e (g x) :=
    ⟨LinearMap.toMatrix' (e.toLinearMap ∘ₗ g), LinearMap.toMatrix'_mulVec _⟩
  have log_house : intertwines_ad D.L L α := fun x => ext_iff_mulVec.2 fun y => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, a, a, a, ← he]
    refine congrArg e (Subtype.ext ?_)
    rw [LieSubalgebra.coe_bracket, g1, g1, g1, ← matrix_rat_cast_vec_mul, ← ad_commutes_with_cast, R.lie, Ring.lie_def]
  have k : ∀ x, norm_at_infty e (map_int_poly_to_rat ℂ α *ᵥ x) = R.ρ x := fun x => by
    rw [rho_linear_decomposition R.ρ]
    refine (rho_linear_decomposition (norm_at_infty e ∘ₗ (map_int_poly_to_rat ℂ α).mulVecLin) x).trans (Finset.sum_congr rfl fun k _ => congrArg _ ?_)
    rw [← v1, LinearMap.comp_apply, mulVecLin_apply, matrix_rat_cast_vec_mul, a]
    exact (cast_rational_vector_eq_symm_fst e _).trans (congrArg _ (e.symm_apply_apply _))
  have j : unit_conjugate (map_to_real_x α *ᵥ D.y₀) = map_int_poly_to_rat ℂ α *ᵥ unit_conjugate D.y₀ := (mat_vec_mul_commutes_real_embedding _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => ofReal_ratCast _))
  let R' : structure_lt_m L (map_to_real_x α *ᵥ D.y₀) E (Fin (r + 1)) := ⟨norm_at_infty e, R.h, ad_commutator_expansion _ fun i j => by
      have := cast_rational_vector_eq_symm_fst e (e ⁅e.symm (Pi.single i 1), e.symm (Pi.single j 1)⁆)
      rw [e.symm_apply_apply, he, e.apply_symm_apply, e.apply_symm_apply] at this
      exact this.symm.trans ((Fintype.linearCombination_apply _ _ _).trans (Finset.sum_congr rfl fun k _ => by
        rw [Function.comp, ad_single_entry_computation, Rat.cast_intCast])),
    fun x => (trace_zero_and_conjugate_diagonal_identity e x).1, fun l p q => by
      rw [norm_at_infty, Fintype.linearCombination_apply_single, one_smul]; exact (e.symm _).2.1 p q, R.hm, fun x => (trace_zero_and_conjugate_diagonal_identity e x).2,
    vanishing_under_all_ring_autos_implies_zero e K, fun σ => by rw [j, reindexed_product_function, k]; exact R.eigenvalue_equation_for_P_e σ⟩
  have s := fun M => existence_of_galois_equivariant_matrix e K cm.2.1 (fun a m => (cm.2.2 starRingAut a m).1) R.hm R.h_nonzero (M := M)
  have surjectivity_alpha : ∀ p q, p ≠ q → ∃ x : vec_2 n ℂ, (∀ k, x k ∈ E) ∧ R'.ρ x = single p q 1 ∧ x ∈ R'.is_pull_family := fun p q d =>
    (s _ (fun a b => by rw [single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (trace_single_eq_of_ne _ _ _ d)).imp
      fun x h => ⟨h.1, h.2.1, h.2.2.1⟩
  have pt := R'.scaled_y0 cm fun x u => funext fun l => ofReal_eq_zero.1 (congrFun (R'.inj (unit_conjugate x) fun σ => eval2_U_j_scaling (R'.tr _) fun p q d => by
    obtain ⟨w, -, b, -⟩ := surjectivity_alpha p q d
    rw [← b, ← R'.lie, ← star_left_inverse σ w, ← star_commutes_with_ad_mul_vec, ad_complex_lifts_real, u, Matrix.map_zero _ ofReal_zero, zero_mulVec, Q_times_opaque_zero_le_J, map_zero]) l)
  obtain ⟨P, hP⟩ := R'.linear_form_in_ideal cm height_zero_real surjectivity_alpha fun W w x => by
    rw [pi_eq_sum_univ' x]
    refine sum_mem fun l _ => W.smul_mem _ ((W.smul_mem_iff (two_ne_zero' ℂ)).1 ?_)
    obtain ⟨y, -, -, b, c⟩ := s _ (e.symm (Pi.single l 1)).2.1 (e.symm (Pi.single l 1)).2.2.1
    have := c (e.symm _).2
    rw [Subtype.coe_eta, e.apply_symm_apply] at this
    exact (congrArg (· ∈ W) (this.trans (congrArg _ (v1 l)))).mp (sum_mem fun t _ => w _ _ b)
  have i : Function.Injective α.mulVec := (injective_iff_map_eq_zero α.mulVecLin).2 fun x u =>
    R.rho_injective_on_rationals ((g1 x).symm.trans (congrArg _ (e.map_eq_zero_iff.1 ((a x).symm.trans u))))
  refine ⟨⟨n, L, _, pt⟩, α, intertwiner_trivial_at_zero lie_algebra_property_instance log_house i (mem_connectedComponentIn D.mem) pt (mem_connectedComponentIn pt), rfl, i, P,
    ⟨hP.1, nonzero_mu_component P pt fun u => z (funext fun l => ofReal_eq_zero.1 (congrFun (R.inj (unit_conjugate D.y₀) fun σ => ?_) l))⟩, R', rfl, k,
    fun M m => ⟨e ⟨M, m⟩, (cast_rational_vector_eq_symm_fst e _).trans (congrArg _ (e.symm_apply_apply _))⟩, hP.2⟩
  rw [← k, ← reindexed_product_function, ← j, u, show unit_conjugate (0 : vec_2 n ℝ) = 0 from funext fun _ => ofReal_zero, Q_times_opaque_zero_le_J, map_zero]

def inductive_reduction_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) E r A (P : root_data_structure D.L D.y₀ E (r := r) A ⊤), matrix_entrywise_bounded_analytic E → D.y₀ ≠ 0 → Ab A (Set.range P.μ) →
  ∃ (D' : data_bundle_almost_complex_lattice_automorphic) (α : Matrix (Fin D'.n) (Fin D.n) ℚ), morphism_data_spectral_diophantine_framework D D' α 0 ∧ D'.y₀ = map_to_real_x α *ᵥ D.y₀ ∧ Function.Injective α.mulVec ∧
    ∃ r', 2 ≤ r' ∧ ∃ P' : root_data_structure D'.L D'.y₀ E (CartanMatrix.A r') ⊤, P'.normalization_structure ∧ ∃ σ, P'.μ σ ≠ 0
theorem ad_invariant_bot : inductive_reduction_property := fun D E _ _ P cm z ad_orthogonality => by
  obtain ⟨s, a, ⟨R⟩⟩ := rep P D.mem cm ad_orthogonality
  have := a.card_pos
  obtain ⟨R⟩ := R.support_image (Fintype.equivFinOfCardEq (α := s × Fin 3) (n := s.card * 3 - 1 + 1) (by simp; omega)).symm
  obtain ⟨D', α, b, c, d, P', e, -⟩ := R.trace_zero_sl2_subalgebra cm (by omega) z
  exact ⟨D', α, b, c, d, _, by omega, P', e⟩
theorem nonzero_basepoint_reduction_lie_representation_star : existence_of_main_setup := fun D E r A P cm _ z ad_orthogonality => by
  obtain ⟨D', α, a, -, -, r', b, P', c, d⟩ := ad_invariant_bot D E r A P cm z ad_orthogonality
  exact ⟨D', α, 0, a, ⟨⟨1, fun _ => r', fun _ => _, fun _ => ⊤, fun _ => P', cm, ⟨iSup_const, fun i j d =>
    (d (Subsingleton.elim i j)).elim⟩, fun _ => ⟨c, cartan_matrix_positive_definite.1, b, d⟩⟩⟩⟩
end almost_complex_lattice_automorphic.LT.M
