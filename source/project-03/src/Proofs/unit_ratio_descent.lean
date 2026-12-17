module
public import Proofs.diaphragm_descent_data

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

variable {B S R K C : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]

private theorem unit_ratio_in_set [Algebra R K] (x : C → Kˣ) (a c : C) :
    ((x a * (x c)⁻¹ : Kˣ) : K) ∈ ratio_subalgebra_descent_data_frobenius_lifting R x c :=
  Algebra.subset_adjoin ⟨a, rfl⟩

private theorem algebra_map_unit_ratio_commutes [Algebra S K] {x : C → Sˣ} {y : C → Kˣ}
    (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (a c : C) :
    algebraMap S K ((x a * (x c)⁻¹ : Sˣ) : S) = ((y a * (y c)⁻¹ : Kˣ) : K) := by
  obtain rfl : y = fun a => Units.map (algebraMap S K : S →* K) (x a) :=
    funext fun a => Units.ext (hy a)
  rw [← map_inv, ← map_mul]
  rfl

private theorem adjoin_eq_unit_ratio_image [Algebra R K] [Algebra S K] {x : C → Sˣ}
    {y : C → Kˣ} (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (c : C) :
    ratio_subalgebra_descent_data_frobenius_lifting R y c =
      Algebra.adjoin R (algebraMap S K '' Set.range fun a => ((x a * (x c)⁻¹ : Sˣ) : S)) := by
  rw [ratio_subalgebra_descent_data_frobenius_lifting, ← Set.range_comp]
  simp only [Function.comp_def, algebra_map_unit_ratio_commutes hy]

private theorem algebra_map_preserves_subalgebra_membership [Algebra B S] [Algebra B R] [Algebra B K]
    [Algebra R K] [Algebra S K] [IsScalarTower B R K] [IsScalarTower B S K] {x : C → Sˣ}
    {y : C → Kˣ} (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (c : C) {v : S}
    (boolean_component_weight : v ∈ ratio_subalgebra_descent_data_frobenius_lifting B x c) : algebraMap S K v ∈ ratio_subalgebra_descent_data_frobenius_lifting R y c := by
  rw [adjoin_eq_unit_ratio_image hy]
  unfold ratio_subalgebra_descent_data_frobenius_lifting at boolean_component_weight
  induction boolean_component_weight using Algebra.adjoin_induction with
  | mem v boolean_component_weight => exact Algebra.subset_adjoin (Set.mem_image_of_mem _ boolean_component_weight)
  | algebraMap b =>
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply B R K]
    exact Subalgebra.algebraMap_mem _ _
  | add v w _ _ boolean_component_weight hw => rw [map_add]; exact add_mem boolean_component_weight hw
  | mul v w _ _ boolean_component_weight hw => rw [map_mul]; exact mul_mem boolean_component_weight hw

private theorem pushout_adjoin_is_top [Algebra B S] [Algebra B R] [Algebra B K]
    [Algebra R K] [Algebra S K] [IsScalarTower B R K] [IsScalarTower B S K]
    [Algebra.IsPushout B R S K] : Algebra.adjoin R (Set.range (algebraMap S K)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  refine (Algebra.IsPushout.out (R := B) (S := R) (R' := S) (S' := K)).inductionOn z
    (fun v => Algebra.subset_adjoin ⟨v, rfl⟩) (fun r _ hz => Subalgebra.smul_mem _ hz r)
    fun _ _ hz hw => add_mem hz hw

private theorem unit_ratio_coprime_existence [Algebra B S] [Algebra R K] [Algebra S K]
    (h_ratio_in_oval : unit_ratio_closure_property) {x : C → Sˣ} {y : C → Kˣ} {o : C} (hxo : x o = 1)
    (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (c c' : C) (v : S)
    (boolean_component_weight : v ∈ ratio_subalgebra_descent_data_frobenius_lifting B x c) :
    ∃ τ ∈ ratio_subalgebra_descent_data_frobenius_lifting B x c', τ * v ∈ ratio_subalgebra_descent_data_frobenius_lifting B x c' ∧
      ∃ θ ∈ ratio_subalgebra_descent_data_frobenius_lifting R y c ⊔ ratio_subalgebra_descent_data_frobenius_lifting R y c', θ * algebraMap S K τ = 1 := by
  obtain ⟨N, hN⟩ := (h_ratio_in_oval B S C x o hxo).2 c c' v boolean_component_weight
  refine ⟨_, pow_mem (unit_ratio_in_set x c c') N, hN, ((y c' * (y c)⁻¹ : Kˣ) : K) ^ N,
    Algebra.mem_sup_left (pow_mem (unit_ratio_in_set y c' c) N), ?_⟩
  rw [map_pow, algebra_map_unit_ratio_commutes hy, ← mul_pow, ← Units.val_mul,
    show y c' * (y c)⁻¹ * (y c * (y c')⁻¹) = 1 by group, Units.val_one, one_pow]

theorem diaphragm_main_implication_instance : diaphragm_main_implication := by
  intro hsplit h_ratio_in_oval homogeneous_poly_deriv_at_zero hframe B S R K C _ _ _ _ _ _ _ _ _ _ _ _ _ _ g n n' 𝔞 x y o e hn hxo
    hy hadj hsmooth h_divisibility_6 h_matrix_identity_2 hinj hypothesis_name h_homogeneous_in_set
  have hyo : y o = 1 := Units.ext (by rw [hy, hxo, Units.val_one, map_one, Units.val_one])
  obtain ⟨D, wronskian_recurrence, h_bound_29, h_weyl_norm⟩ := hframe B S g e
  choose F hF h_deriv_at_zero_3 using fun a => homogeneous_poly_deriv_at_zero B S R K (D a)
  refine ⟨{
    base := algebraMap B R
    red := algebraMap S K
    residue_map_coe_eq_residue := fun b =>
      (IsScalarTower.algebraMap_apply B S K b).symm.trans (IsScalarTower.algebraMap_apply B R K b)
    injective := hinj
    adjoin_range_eq_top := pushout_adjoin_is_top (B := B)
    lt := hn
    jacobian_alg_hom := ratio_subalgebra_descent_data_frobenius_lifting B x
    adjoin_subalgebra := ratio_subalgebra_descent_data_frobenius_lifting R y
    overlap := fun c c' => ratio_subalgebra_descent_data_frobenius_lifting R y c ⊔ ratio_subalgebra_descent_data_frobenius_lifting R y c'
    pole := fun c => ((y c)⁻¹ : Kˣ)
    origin := o
    in_O := fun c => by
      simpa [hyo] using unit_ratio_in_set (R := R) y o c
    pole_order := by simp [hyo]
    red_in_teichmuller_prod := fun c _ boolean_component_weight => algebra_map_preserves_subalgebra_membership hy c boolean_component_weight
    teichmuller_overlap := fun _ _ => le_sup_left
    teich_overlap := fun _ _ => le_sup_right
    exists_unit := (h_ratio_in_oval B S C x o hxo).1 hadj
    h_jacobian_transfer := unit_ratio_coprime_existence h_ratio_in_oval hxo hy
    smooth := hsmooth
    derivation_family := D
    field := F
    field_red_commutes := hF
    field_preserves_product := fun a c z hz => by
      have hs : ∀ v ∈ Set.range fun b => ((x b * (x c)⁻¹ : Sˣ) : S),
          D a v ∈ Algebra.adjoin B (Set.range fun b => ((x b * (x c)⁻¹ : Sˣ) : S)) :=
        fun v boolean_component_weight => h_weyl_norm _ (by rintro _ ⟨b, rfl⟩ a'; exact h_divisibility_6 c b a') a v
          (Algebra.subset_adjoin boolean_component_weight)
      rw [adjoin_eq_unit_ratio_image hy] at hz ⊢
      exact h_deriv_at_zero_3 a _ hs z hz
    coframe := e
    expand := wronskian_recurrence
    dual := fun c a => by
      obtain ⟨m, u, v, huv, he⟩ := h_matrix_identity_2 c a
      exact ⟨m, u, v, huv, h_bound_29 a m u v he⟩
    cech := hsplit R K C 𝔞 y o n hypothesis_name hyo h_homogeneous_in_set },
    rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, fun a v => ?_⟩
  rw [wronskian_recurrence v, e.repr_sum_self]

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
