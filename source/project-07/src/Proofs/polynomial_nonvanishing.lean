module
public import Proofs.bivariate_poly_density

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
open MvPolynomial

namespace sign_flip_nonvanishing

def sign_type_apply (a b : ℤ) : Fin 2 → lie_adjoint_and_bilinear_forms := ![C (a : ℚ) * X 0, C (b : ℚ) * X 1]

theorem aeval_involution_is_involutive (a b : ℤ) (ha : a * a = 1) (hb : b * b = 1) :
    (aeval (sign_type_apply a b)).comp (aeval (sign_type_apply a b)) = AlgHom.id ℚ lie_adjoint_and_bilinear_forms := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp only [sign_type_apply]
    simp only [map_intCast, Fin.isValue, aeval_eq_bind₁, Fin.zero_eta, AlgHom.coe_comp,
      Function.comp_apply, bind₁_X_right, Matrix.cons_val_zero, map_mul, AlgHom.coe_id, id_eq,
      ← mul_assoc]
    rw [← Int.cast_mul, ha, Int.cast_one, one_mul]
  · simp only [sign_type_apply]
    simp only [map_intCast, Fin.isValue, aeval_eq_bind₁, Fin.mk_one, AlgHom.coe_comp,
      Function.comp_apply, bind₁_X_right, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul,
      AlgHom.coe_id, id_eq, ← mul_assoc]
    rw [← Int.cast_mul, hb, Int.cast_one, one_mul]

def sign_flip_alg_equiv (a b : ℤ) (ha : a * a = 1) (hb : b * b = 1) : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms :=
  AlgEquiv.ofAlgHom (aeval (sign_type_apply a b)) (aeval (sign_type_apply a b))
    (aeval_involution_is_involutive a b ha hb) (aeval_involution_is_involutive a b ha hb)

theorem sign_flip_alg_equiv_eval (a b : ℤ) (ha : a * a = 1) (hb : b * b = 1) (z : ℚ × ℚ) :
    half_module (sign_flip_alg_equiv a b ha hb) z = ((a : ℚ) * z.1, (b : ℚ) * z.2) := by
  simp [half_module, sign_flip_alg_equiv, ev, sign_type_apply]

theorem nonvanishing_subset_mono {f : lie_adjoint_and_bilinear_forms} {S S' : Set (ℚ × ℚ)} (hS : S ⊆ S') (h : schneider_transcendence_height f S) :
    schneider_transcendence_height f S' := by
  rcases h with ⟨σ, c₀, h0, hd, hl⟩ | volume_real_thin_eq | ⟨hq, hb⟩
  · refine Or.inl ⟨σ, c₀, h0, hd, fun c hc => ?_⟩
    obtain ⟨t₀, ht⟩ := hl c hc
    exact ⟨t₀, fun t h_norm_sq_nonneg => hS (ht t h_norm_sq_nonneg)⟩
  · exact Or.inr (Or.inl volume_real_thin_eq)
  · refine Or.inr (Or.inr ⟨hq, fun ⟨M, b, hM, hb'⟩ => hb ⟨M, b, hM, fun z hz => hb' z (hS hz)⟩⟩)

theorem degree_le_one_nonvanishing {g : lie_adjoint_and_bilinear_forms} (h : g.degreeOf 0 ≤ 1) : schneider_transcendence_height g Set.univ :=
  Or.inl ⟨AlgEquiv.refl, 0, by simp [half_module, ev], h, fun _ _ => ⟨0, fun _ _ => trivial⟩⟩

theorem total_degree_le_two_nonvanishing (hL : low_degree_trichotomy) {g : lie_adjoint_and_bilinear_forms} (h : g.totalDegree ≤ 2) : schneider_transcendence_height g Set.univ := by
  rcases hL g Set.univ h fun _ => ⟨0, fun _ _ _ => trivial⟩ with hl | ht | hd
  · exact Or.inl hl
  · exact Or.inr (Or.inl ht)
  · exact degree_le_one_nonvanishing hd

theorem main_disjunction_nonvanishing (hT : algebraic_equivariance_properties) (hL : low_degree_trichotomy) (hM : field_galois_approximation) (f : lie_adjoint_and_bilinear_forms) (a b : ℤ) (ha : a * a = 1)
    (hb : b * b = 1) : schneider_transcendence_height f Set.univ ∨ bounded_value_set_cardinality f (half_module (sign_flip_alg_equiv a b ha hb) '' gowers_sphere_energy_bounds) := by
  have ha' : (a : ℚ) * a = 1 := by exact_mod_cast ha
  have hb' : (b : ℚ) * b = 1 := by exact_mod_cast hb
  set σ := sign_flip_alg_equiv a b ha hb
  have h0 : half_module σ 0 = 0 := by simp [σ, sign_flip_alg_equiv_eval]
  have h_intro_39 : schneider_transcendence_height (σ f) Set.univ → schneider_transcendence_height f Set.univ := fun h =>
    (hT σ f Set.univ h0).2.2.2.2.2.1 (by simpa using h)
  rcases le_or_gt (σ f).totalDegree 2 with hd | hd
  · exact Or.inl (h_intro_39 (total_degree_le_two_nonvanishing hL hd))
  rcases hM (σ f) hd with hs | hs
  · refine Or.inr ((hT σ f gowers_sphere_energy_bounds h0).2.2.2.2.2.2 (fun z => ⟨(a * z.1, b * z.2), ?_⟩) hs)
    simp only [σ, sign_flip_alg_equiv_eval]
    push_cast
    rw [← mul_assoc, ← mul_assoc, ha', hb', one_mul, one_mul]
  · exact Or.inl (h_intro_39 (nonvanishing_subset_mono (Set.subset_univ _) hs))

theorem nonneg_quadrant_in_image (a b : ℤ) (ha : a * a = 1) (hb : b * b = 1) :
    {z : ℚ × ℚ | 0 ≤ (a : ℚ) * z.1 ∧ 0 ≤ (b : ℚ) * z.2} ⊆ half_module (sign_flip_alg_equiv a b ha hb) '' gowers_sphere_energy_bounds := by
  have ha' : (a : ℚ) * a = 1 := by exact_mod_cast ha
  have hb' : (b : ℚ) * b = 1 := by exact_mod_cast hb
  intro z hz
  refine ⟨((a : ℚ) * z.1, (b : ℚ) * z.2), hz, ?_⟩
  rw [sign_flip_alg_equiv_eval, ← mul_assoc, ← mul_assoc, ha', hb', one_mul, one_mul]

end sign_flip_nonvanishing

open sign_flip_nonvanishing in
theorem univ_set_implication_main : univ_set_implication := by
  intro hS hT hL hM f
  have key : ∀ a b : ℤ, a * a = 1 → b * b = 1 →
      schneider_transcendence_height f Set.univ ∨ bounded_value_set_cardinality f {z : ℚ × ℚ | 0 ≤ (a : ℚ) * z.1 ∧ 0 ≤ (b : ℚ) * z.2} :=
    fun a b ha hb =>
      (main_disjunction_nonvanishing hT hL hM f a b ha hb).imp_right ((hS f).1 _ _ (nonneg_quadrant_in_image a b ha hb))
  rcases key 1 1 (by norm_num) (by norm_num) with h₁ | h₁
  · exact Or.inr h₁
  rcases key 1 (-1) (by norm_num) (by norm_num) with h₂ | h₂
  · exact Or.inr h₂
  rcases key (-1) 1 (by norm_num) (by norm_num) with h₃ | h₃
  · exact Or.inr h₃
  rcases key (-1) (-1) (by norm_num) (by norm_num) with h₄ | h₄
  · exact Or.inr h₄
  have hu := (hS f).2.1 _ _ ((hS f).2.1 _ _ ((hS f).2.1 _ _ h₁ h₂) h₃) h₄
  refine Or.inl ((hS f).1 _ _ (fun z _ => ?_) hu)
  rcases le_total 0 z.1 with h | h <;> rcases le_total 0 z.2 with h' | h' <;> simp [h, h']

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
