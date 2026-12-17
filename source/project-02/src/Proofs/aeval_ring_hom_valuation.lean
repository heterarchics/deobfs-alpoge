module
public import Proofs.algebraic_independence_approx

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace galois_valuation_approximation_2

private theorem aeval_commutes_with_alg_hom_galois_valuation_approximation_3 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem aeval_int_poly_commutes_with_ring_hom {σ A B : Type} [CommRing A] [CommRing B] (g : A →+* B) (w : σ → A)
    (q : MvPolynomial σ ℤ) : aeval (fun l => g (w l)) q = g (aeval w q) :=
  aeval_commutes_with_alg_hom_galois_valuation_approximation_3 g.toIntAlgHom w q

theorem valuation_ring_covering_with_integral_point (S : number_field_setup) {Ω : Type} [Field Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.pointed_stalk_hom Ω) (ξ : Fin (S.r + 1) → Ω) (hP : P.compatibility_condition_extension_data_boundedness ξ)
    (O : ValuationSubring Ω) (hE : ∀ c, algebraMap S.E Ω c ∈ O) (hξ : def_valuation_dominance S.ω.Λ O ξ) {N : ℕ}
    (s : Fin N → S.G.pointed_stalk_hom S.E) (orthogonal_pair_l : Fin (S.r + 1)) (q : MvPolynomial (Fin (S.r + 1)) ℤ)
    (hcov : ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.pointed_stalk_hom M),
      ∃ j, ∀ τ, ∃ x, (X - S.const M (S.base_tag_true τ (s j))).compatibility_condition_extension_data_boundedness x ∧ x orthogonal_pair_l = 1 ∧ aeval x q ≠ 0) :
    ∃ j, ∀ τ, ∃ x, (P - S.const Ω (S.base_tag_true τ (s j))).compatibility_condition_extension_data_boundedness x ∧ x orthogonal_pair_l = 1 ∧ aeval x q ≠ 0 ∧ (∀ l, x l ∈ O) ∧
      (aeval x q)⁻¹ ∈ O := by
  classical
  let f : S.E →+* O := (algebraMap S.E Ω).codRestrict O hE
  let π : O →+* IsLocalRing.ResidueField O := IsLocalRing.residue O
  letI : Algebra S.k O := (f.comp (algebraMap S.k S.E)).toAlgebra
  letI : Algebra S.E (IsLocalRing.ResidueField O) := (π.comp f).toAlgebra
  letI : Algebra S.k (IsLocalRing.ResidueField O) := ((π.comp f).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E (IsLocalRing.ResidueField O) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let i : O →ₐ[S.k] Ω :=
    { O.subtype with commutes' := fun c => (IsScalarTower.algebraMap_apply S.k S.E Ω c).symm }
  let φ : O →ₐ[S.k] IsLocalRing.ResidueField O := { π with commutes' := fun _ => rfl }
  obtain ⟨o, h_nonvanishing_2, h_inr_eq_one, h_ball_exists⟩ := hξ
  let a : Fin (S.r + 1) → O := fun l => ⟨ξ l / ξ o, h_ball_exists l⟩
  have hPa : P.compatibility_condition_extension_data_boundedness fun l => i (a l) := by
    have h := hP.smul (inv_ne_zero h_inr_eq_one)
    have he : (fun l => i (a l)) = (ξ o)⁻¹ • ξ := funext fun l => by
      show ξ l / ξ o = (ξ o)⁻¹ * ξ l
      rw [div_eq_inv_mul]
    rw [he]
    exact h
  have hao : a o = 1 := Subtype.ext (div_self h_inr_eq_one)
  obtain ⟨X, hX⟩ : ∃ X : S.G.pointed_stalk_hom (IsLocalRing.ResidueField O), X.compatibility_condition_extension_data_boundedness fun l => φ (a l) := by
    refine gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point S.homogeneous (fun t => ?_) ⟨o, h_nonvanishing_2, by show φ (a o) ≠ 0; rw [hao, map_one]; exact one_ne_zero⟩
    have h0 := hPa.system_aeval_vanishing S.homogeneous t
    rw [aeval_commutes_with_alg_hom_galois_valuation_approximation_3 i a] at h0
    rw [aeval_commutes_with_alg_hom_galois_valuation_approximation_3 φ a, (map_eq_zero_iff i Subtype.val_injective).1 h0, map_zero]
  obtain ⟨j, hj⟩ := hcov (IsLocalRing.ResidueField O) X
  refine ⟨j, fun τ => ?_⟩
  obtain ⟨x', hx', h_exists_x_2, h_x_in_q⟩ := hj τ
  obtain ⟨o', y, -, hy⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous (S.base_tag_true τ (s j))
  have h_y_in_omega : (S.const Ω (S.base_tag_true τ (s j))).compatibility_condition_extension_data_boundedness fun l => i (f (y l)) :=
    S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) hy
  have is_step_fn : (S.const (IsLocalRing.ResidueField O) (S.base_tag_true τ (s j))).compatibility_condition_extension_data_boundedness fun l => φ (f (y l)) :=
    S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k S.E (IsLocalRing.ResidueField O)) hy
  obtain ⟨z, h_product_rule_2, house_bound_z⟩ := S.G.difference_evaluation_exists i Subtype.val_injective φ a (fun l => f (y l)) hPa h_y_in_omega hX is_step_fn
  obtain ⟨u, hu, hzu⟩ := hx'.kernel_eq_image_pi_smul house_bound_z
  have h_eval_vanishes : ∀ l, π (z l) = u * x' l := fun l => congrFun hzu l
  have h_cross_block : π (z orthogonal_pair_l) = u := by rw [h_eval_vanishes, h_exists_x_2, mul_one]
  obtain ⟨b, hb⟩ : ∃ b : O, z orthogonal_pair_l * b = 1 :=
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by rw [h_cross_block]; exact hu)).exists_right_inv
  have h_nonvanishing : (b : Ω) ≠ 0 := right_ne_zero_of_mul_eq_one (congrArg Subtype.val hb)
  have hπ : ∀ l, π (z l * b) = x' l := fun l => by
    have h1 : u * π b = 1 := by rw [← h_cross_block, ← map_mul, hb, map_one]
    rw [map_mul, h_eval_vanishes]
    linear_combination x' l * h1
  obtain ⟨c, hc⟩ : ∃ c : O, aeval (fun l => z l * b) q * c = 1 := by
    refine ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 ?_).exists_right_inv
    rw [← aeval_int_poly_commutes_with_ring_hom π]
    simp only [hπ]
    exact h_x_in_q
  have c_choice_2 : ((aeval (fun l => z l * b) q : O) : Ω) * (c : Ω) = 1 := congrArg Subtype.val hc
  have hx : aeval (fun l => i (z l * b)) q = ((aeval (fun l => z l * b) q : O) : Ω) :=
    aeval_int_poly_commutes_with_ring_hom (algebraMap O Ω) _ q
  refine ⟨fun l => i (z l * b), ?_, ?_, ?_, fun l => (z l * b).2, ?_⟩
  · have h := h_product_rule_2.smul h_nonvanishing
    have he : (fun l => i (z l * b)) = (b : Ω) • fun l => i (z l) := funext fun l => by
      show (z l : Ω) * b = (b : Ω) * z l
      ring
    rw [he]
    exact h
  · show ((z orthogonal_pair_l * b : O) : Ω) = 1
    rw [hb]
    rfl
  · rw [hx]
    exact left_ne_zero_of_mul_eq_one c_choice_2
  · rw [hx, inv_eq_of_mul_eq_one_right c_choice_2]
    exact c.2

end galois_valuation_approximation_2

end valuation_height_bounds_3.derivation_height_main
