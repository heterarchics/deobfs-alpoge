import Proofs.theta_series_modular_space
import Proofs.empty_2

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix

variable {g h k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem shimura_data_matrix_quadratic_forms.comap_alg_hom (X : shimura_data_matrix_quadratic_forms g k Γ) {W : Matrix (Fin h) (Fin h) ℂ} (hW : symmetric_positive_definite_imaginary W) {ι : Type} [Fintype ι]
    {φ : ι → pair_of_rational_vectors (Fin h) →ₗ[ℚ] pair_of_rational_vectors (Fin g)} (linear : ∀ i, ∃ N : Matrix (Fin g) (Fin h) ℂ, ∀ a,
      affine_transform X.Ω (replace_form (φ i a)) = N *ᵥ affine_transform W (replace_form a)) (isometry : ∀ a b, ∑ i, cross_term_matrix (φ i a) (φ i b) = cross_term_matrix a b)
    {L : AddSubgroup (pair_of_rational_vectors (Fin h))} {l : ℕ} (l₀ : l ≠ 0) (up : ∀ a ∈ L, ∀ i, l • φ i a ∈ X.lattice) (σ : Γ)
    {u : AddMonoid.End (pair_of_rational_vectors (Fin h) ⧸ L)} (h_inj_cond : ∀ a a' : pair_of_rational_vectors (Fin h), u a = a' → ∀ i,
      X.action σ (l • φ i a : pair_of_rational_vectors (Fin g)) = (l • φ i a' : pair_of_rational_vectors (Fin g))) :
    (∀ a b, ∃ n ≠ 0, ∀ a' b', row_op_closed_property u n a a' → row_op_closed_property u n b b' → σ.1 (ex (cross_term_matrix a b : ℚ)) = ex (cross_term_matrix a' b' : ℚ)) ∧
      ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', is_periodic_function_matrix_quadratic_forms W L (r ^ 2) F ∧ is_periodic_function_matrix_quadratic_forms W L (r ^ 2) F' ∧ conjugation_compatibility_matrix_quadratic_forms σ.1 u F F' := by
  have power (f : ι → ℂ) : ex (∑ i, f i) = ∏ i, ex (f i) := by
    rw [ex, Finset.mul_sum, Complex.exp_sum]
    rfl
  have existence_of_bilinear_forms (n : ι → ℕ) (n₀ : ∀ i, n i ≠ 0) (s : ℕ) {a a'} (m : row_op_closed_property u ((∏ i, n i) * l) a a') (i) :
      row_op_closed_property (X.action σ) (n i) (s • φ i a) (s • φ i a') := by
    have z := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => n₀ i
    refine row_op_closed_property.val_aeval_dvd z (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) ?_
    have e (x) : ((∏ i, n i : ℕ) : ℚ)⁻¹ • s • φ i x = s • l • φ i ((((∏ i, n i) * l : ℕ) : ℚ)⁻¹ • x) := by
      rw [smul_comm, map_smul, ← Nat.cast_smul_eq_nsmul ℚ l, smul_smul (l : ℚ), Nat.cast_mul, _root_.mul_inv_rev,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 l₀)]
    rw [row_op_closed_property, e, e, QuotientAddGroup.mk_nsmul, map_nsmul, h_inj_cond _ _ m, QuotientAddGroup.mk_nsmul _ _ s]
  refine ⟨fun a b => ?_, ?_⟩
  · choose n n₀ hn using fun i => X.pairing σ (φ i a) (φ i b)
    refine ⟨(∏ i, n i) * l, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n₀ i) l₀, fun a' b' ha hb => ?_⟩
    rw [← isometry, ← isometry a', Rat.cast_sum, Rat.cast_sum, power, power, map_prod]
    exact Finset.prod_congr rfl fun i _ => hn i _ _ (by simpa using existence_of_bilinear_forms n n₀ 1 ha i) (by simpa using existence_of_bilinear_forms n n₀ 1 hb i)
  obtain ⟨r, r₀, F, F₀, F', hF, hF', c⟩ := X.conjugate σ
  obtain ⟨t, ht⟩ := not_forall.1 (mt (vanishing_on_lattice_implies_zero_matrix_quadratic_forms_2 X.symm_implies hF.1) F₀)
  obtain ⟨m, m₀, hm⟩ : ∃ m : ℕ, m ≠ 0 ∧ m • t ∈ X.lattice := (integral_lattice_valuation.norm_le_one_clears_denominator t).elim fun m hm =>
    ⟨k * m, mul_ne_zero X.ne_zero hm.1, mul_smul k m t ▸ X.exponent _ hm.2⟩
  obtain ⟨t', move⟩ := X.exists_equiv_data σ (mul_ne_zero two_ne_zero m₀) t
  have hm' : m • t' ∈ X.lattice := by
    have := row_op_closed_property.val_aeval_dvd (mul_ne_zero two_ne_zero m₀) (one_dvd _) move
    simp only [row_op_closed_property, Nat.cast_one, inv_one, one_smul] at this
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul] at hm ⊢
    rw [← this, ← map_nsmul, hm, map_zero]
  choose T hT using fun i => exists_continuous_linear_extension ((m * l) • φ i)
  choose A hA using linear
  have s (x y) : ∑ i, (r ^ 2 : ℕ) * sym (T i x) (T i y) = ((r * (m * l)) ^ 2 : ℕ) * sym x y :=
    embedding_dense_range_sigma_decomposition_and_lattice.induction_on₂ (p := fun x y => ∑ i, (r ^ 2 : ℕ) * sym (T i x) (T i y) = ((r * (m * l)) ^ 2 : ℕ) * sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => by
        simp only [hT, sym_eq_inner_product]
        rw [← isometry, Rat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [bilinear_form_agreement_sigma_decomposition_and_lattice, LinearMap.smul_apply, map_nsmul]
        simp only [nsmul_eq_mul]
        push_cast
        ring) x y
  have form {G x} (hG : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) G) (hx : m • x ∈ X.lattice) :
      is_periodic_function_matrix_quadratic_forms W L ((r * (m * l)) ^ 2) fun a => ∏ i, sqrt_eight_lambda_eta (r ^ 2 : ℕ) (replace_form x) G (T i a) := by
    have small := is_periodic_function_matrix_quadratic_forms.sigma_eval_def (L := X.lattice.map (nsmulAddMonoidHom m)) (t := x) X.symm_implies
      ⟨hG.1, fun _ ⟨y, hy, e⟩ => e ▸ hG.2 _ (nsmul_mem hy m)⟩ fun _ ⟨y, hy, e⟩ => by
        obtain ⟨z, hz⟩ := integer_valued_sequences.bilinear_form_integer_valued (X.le hx) (X.le hy)
        refine ⟨(r ^ 2 : ℕ) * z, ?_⟩
        simp only [← e, Int.cast_mul, Int.cast_natCast, ← hz, bilinear_form_agreement_sigma_decomposition_and_lattice, nsmulAddMonoidHom_apply, map_nsmul,
          LinearMap.smul_apply]
    refine ⟨structure_differentiable_at_zero.prod_2 hW (l := fun _ => (r ^ 2 : ℕ)) (fun _ => X.symm_implies) (fun _ => small.1) (fun i => (T i).toLinearMap)
      (fun i => (m * l) • A i) (fun i x => embedding_dense_range_sigma_decomposition_and_lattice.induction_on (p := fun x => affine_transform X.Ω (T i x) =
        ((m * l) • A i) *ᵥ affine_transform W x) x (isClosed_eq (by unfold affine_transform cast_to_complex; fun_prop) (by unfold affine_transform cast_to_complex; fun_prop))
          fun a => ?_) s, fun w hw => funext fun x => ?_⟩
    · obtain ⟨P, hP⟩ := X.symm_implies.lift_equiv_from_images
      rw [hT, smul_mulVec, ← hA, ← hP, ← map_nsmul]
      exact congrArg P (map_nsmul (AddMonoidHom.mk' replace_form additive_sigma_decomposition_and_lattice) _ _)
    rw [sqrt_eight_lambda_eta, ← Complex.ofReal_mul, ← s, Complex.ofReal_sum, power, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_add, hT, Complex.ofReal_mul]
    exact congrFun (small.2 _ ⟨_, up w hw i, (mul_smul m l _).symm⟩) _
  refine ⟨_, mul_ne_zero r₀ (mul_ne_zero m₀ l₀), _, Function.ne_iff.2 ⟨0, Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (complex_exp_ne_zero_complex_exponential_fundamentals _) (by rwa [map_zero, zero_add])⟩, _, form hF hm, form hF' hm', fun a => ?_⟩
  choose n n₀ hn using fun i => theta_transform_equivariance_automorphic hF' c m₀ hm move ((m * l) • φ i a)
  refine ⟨(∏ i, n i) * l, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n₀ i) l₀, fun a' ha => ?_⟩
  simp only [map_prod, hT]
  exact Finset.prod_congr rfl fun i _ => hn i _ (existence_of_bilinear_forms n n₀ _ ha i)

end matrix_quadratic_forms_2
