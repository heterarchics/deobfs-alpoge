module
public import Proofs.field_extension_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module

private lemma poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma monotone_in_degree_parameter_height_bound_implication_chain {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

private lemma degree_bound_of_one_bounded_complexity_framework {σ : Type} (g : ℕ) : main_estimates_and_descent g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma monotone_growth_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private lemma lift_composition_bound_field_extension_transfer_3 {G G' : ℕ → ℕ} (hL : Lift G G') (b : ℕ) : G (G b) ≤ G' b :=
  (Function.monotone_iterate_of_id_le (monotone_growth_bound hL.1) (by norm_num : 2 ≤ 99) b).trans (hL.2 b)

private lemma height_nonneg_height_bound_algebraic_independence {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma valuation_aeval_mem_and_commutes {ι K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun l ↦ z.val (w l)) P := by
  set h_spec_map_eq : ι → z.A := fun l ↦ ⟨w l, hw l⟩
  have h1 : (aeval h_spec_map_eq P : K) = aeval w P := comp_aeval_apply h_spec_map_eq z.A.subtype.toIntAlgHom P
  have h2 : z.φ (aeval h_spec_map_eq P) = aeval (fun l ↦ z.φ (h_spec_map_eq l)) P :=
    comp_aeval_apply h_spec_map_eq z.φ.toIntAlgHom P
  have boolean_component_weight : ∀ x : z.A, z.val x = z.φ x := fun x ↦ by simp [valuation_data_diophantine_approximation_framework_2.val]
  refine ⟨h1 ▸ (aeval h_spec_map_eq P).2, ?_⟩
  rw [← h1, boolean_component_weight, h2]
  exact congrArg (aeval · P) (funext fun l ↦ (boolean_component_weight (h_spec_map_eq l)).symm)

private lemma valuation_multiplicative_height_bound_algebraic_independence {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, hx, hy, mul_mem hx hy, dite_true, ← map_mul]
  rfl

private lemma valuation_one_height_bound_algebraic_independence {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 1 = 1 := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, one_mem, dite_true, ← map_one z.φ]
  rfl

theorem field_prop_lift_preserves_height_bound : growth_bound_valuation_helpers := by
  classical
  intro G G' hL hS hQ E g ι _ w S hw h_finite w_omega_bound
  have hq : ∀ f ∈ S, bounded_rational_expression (G g) w f := fun f hf ↦
    hS.2.2.2.2.1 E g ι w f hw (h_finite.2 f hf) (w_omega_bound f hf)
  choose a b ha hb corollary_Q hab using hq
  let d : S → E.K := fun f ↦ (aeval w (b f.1 f.2))⁻¹
  refine ⟨Finset.univ.image w ∪ S.attach.image d, ⟨?_, ?_⟩, ?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := Finset.univ) (f := w)
    have h2 := Finset.card_image_le (s := S.attach) (f := d)
    rw [Finset.card_univ] at h1
    rw [Finset.card_attach] at h2
    have h3 : g + g ≤ (g + 2) ^ (g + 2) :=
      calc g + g ≤ (g + 2) ^ 2 := by nlinarith
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 := hL.1.2 g
    have h5 := monotone_growth_bound hL.1 (G g)
    have reduction_coordinate_height_dichotomy := lift_composition_bound_field_extension_transfer_3 hL g
    have h7 := hw.2.1
    have z_sub_x_ne_zero := h_finite.1
    omega
  · have hg : g ≤ G' g := (monotone_growth_bound hL.1 g).trans ((monotone_growth_bound hL.1 _).trans (lift_composition_bound_field_extension_transfer_3 hL g))
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_attach]
    rintro x (⟨l, rfl⟩ | ⟨f, rfl⟩)
    · exact monotone_in_degree_parameter_height_bound_implication_chain hg (hw.2.2 l)
    · refine monotone_in_degree_parameter_height_bound_implication_chain (lift_composition_bound_field_extension_transfer_3 hL g) ((hS.2.1 E (G g) ι).1 w (d f)
        (fun l ↦ monotone_in_degree_parameter_height_bound_implication_chain (monotone_growth_bound hL.1 g) (hw.2.2 l)) ⟨1, b f.1 f.2, degree_bound_of_one_bounded_complexity_framework _,
          hb f.1 f.2, corollary_Q f.1 f.2, ?_⟩)
      rw [mul_inv_cancel₀ (corollary_Q f.1 f.2), map_one]
  · intro F _ _ z hz f hf
    have h_w_ne_zero : ∀ l, w l ∈ z.A := fun l ↦
      hz _ (Finset.mem_union_left _ (Finset.mem_image_of_mem w (Finset.mem_univ l)))
    have h_val_nonneg : d ⟨f, hf⟩ ∈ z.A :=
      hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem d (Finset.mem_attach S ⟨f, hf⟩)))
    obtain ⟨h_succ_le_pow_two, hav⟩ := valuation_aeval_mem_and_commutes z w h_w_ne_zero (a f hf)
    obtain ⟨bound_le_t, hbv⟩ := valuation_aeval_mem_and_commutes z w h_w_ne_zero (b f hf)
    have hfeq : f = aeval w (a f hf) * d ⟨f, hf⟩ :=
      (eq_mul_inv_iff_mul_eq₀ (corollary_Q f hf)).2 (by rw [mul_comm]; exact hab f hf)
    have hfA : f ∈ z.A := hfeq ▸ mul_mem h_succ_le_pow_two h_val_nonneg
    have kernel_nonzero : aeval (fun l ↦ z.val (w l)) (b f hf) ≠ 0 := by
      intro h0
      have h := valuation_multiplicative_height_bound_algebraic_independence z bound_le_t h_val_nonneg
      rw [mul_inv_cancel₀ (corollary_Q f hf), valuation_one_height_bound_algebraic_independence, hbv, h0, zero_mul] at h
      exact one_ne_zero h
    have hquot : bounded_rational_expression (G g) (fun l ↦ z.val (w l)) (z.val f) :=
      ⟨a f hf, b f hf, ha f hf, hb f hf, kernel_nonzero, by rw [← hbv, ← hav, ← valuation_multiplicative_height_bound_algebraic_independence z bound_le_t hfA, hab f hf]⟩
    refine (hQ (G g) F ι _ _ hquot).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact_mod_cast lift_composition_bound_field_extension_transfer_3 hL g
    · exact add_nonneg zero_le_one (Finset.sum_nonneg fun l _ ↦ height_nonneg_height_bound_algebraic_independence _)

end bounded_height_framework.V.algebraic_independence_bounding.Field
