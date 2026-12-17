module

public import Proofs.probabilistic_independence_bounds_3
public import Proofs.lattice_valuation_preservation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_tag_submodule
open normed_smul_metric_space katet_metric_space finite_strict_complete_distance

section group_action_on_matroid
variable {K : Type} [Field K] {N : finite_strict_complete_distance.{0} K} {Γ T : Type}

def matrix_step_sub {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) : N.Sub κ :=
  ⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun k => t k i) ((x i).step (α i))

theorem hom_preserves_matrix_step_sub {N' : finite_strict_complete_distance.{0} K} (φ : N.tomatroid_structure_entropy_decomposition_determinant_2.Hom N'.tomatroid_structure_entropy_decomposition_determinant_2)
    (h : ∀ A : N.Sub Unit, log_cubed_bound (M := N') (φ.app Unit A) = log_cubed_bound A) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) :
    φ.app κ (matrix_step_sub t x α) = matrix_step_sub t (fun i => cone_maps_to_cone φ h (x i)) α := by
  simp only [matrix_step_sub, app_preserves_supremum_matroid_filtration_valuation_2, φ.hom_commutes_with_smul_span, isometry_step_commutes]

def rank_invariant_under_action (x : T → N.F) (σ : Γ → T → T) : Prop :=
  ∀ (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (a : ι → T) (α : ι → ℝ),
    log_cubed_bound (matrix_step_sub t (fun i => x (σ g (a i))) α) = log_cubed_bound (matrix_step_sub t (fun i => x (a i)) α)

theorem existence_of_shift_homomorphism {x : T → N.F} {σ : Γ → T → T} (inv : rank_invariant_under_action x σ) {o : T} (ho : x o = 0)
    (hσ : ∀ g, x (σ g o) = 0)
    (gen : ∀ (ι : Type) [Fintype ι], N.approximable_set_matroid_filtration_valuation (Set.range fun q : T × ℝ => (x q.1).step q.2) ι = Set.univ) (g : Γ) :
    ∃ ψ : N.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2, (∀ τ α, ψ.app Unit ((x τ).step α) = (x (σ g τ)).step α) ∧
      ∀ (ι : Type) [Fintype ι] (A : N.Sub ι), log_cubed_bound (M := N) (ψ.app ι A) = log_cubed_bound A := by
  let r : Option (T × ℝ) → T × ℝ := fun q => q.getD (o, 0)
  have range : (Set.range fun q => (x (r q).1).step (r q).2) = Set.range fun q : T × ℝ => (x q.1).step q.2 :=
    Function.Surjective.range_comp (f := r) (fun q => ⟨some q, rfl⟩) fun q : T × ℝ => (x q.1).step q.2
  obtain ⟨ψ, hψ, hlg⟩ := ultraproduct_hom_extension N N (fun q => (x (r q).1).step (r q).2) (fun q => (x (σ g (r q).1)).step (r q).2)
    (by simp [r, ho, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]) (by simp [r, hσ, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]) (fun ι _ => by rw [range, gen])
    fun a t => (inv g t (fun i => (r (a i)).1) fun i => (r (a i)).2).symm
  exact ⟨ψ, fun τ α => hψ (some (τ, α)), hlg⟩

theorem group_action_realization [Group Γ] {x : T → N.F} {σ : Γ → T → T} (one : ∀ τ, σ 1 τ = τ)
    (mul : ∀ g h τ, σ (g * h) τ = σ g (σ h τ)) (inv : rank_invariant_under_action x σ) {o : T} (ho : ∀ g, x (σ g o) = 0) :
    ∃ (M₀ : finite_strict_complete_distance.{0} K) (φ : M₀.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
      (hφ : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), log_cubed_bound (M := N) (φ.app ι S) = log_cubed_bound S) (a : group_action_on_matroid Γ M₀) (x₀ : T → M₀.F),
      M₀.top_val = N.top_val ∧ (∀ τ, cone_maps_to_cone φ (hφ Unit) (x₀ τ) = x τ) ∧ ∀ g τ, a.to_module_map g (x₀ τ) = x₀ (σ g τ) := by
  let 𝒰 : Set (N.Sub Unit) := Set.range fun q : T × ℝ => (x q.1).step q.2
  have hφ := fun (ι : Type) [Fintype ι] => N.compatible_with_gen 𝒰 (ι := ι)
  choose x₀ hx₀ using fun τ => surjective_functor_on_range (N.place_hom_to_valuation 𝒰) (hφ Unit) (y := x τ) fun α =>
    (N.mem_range_iff_mem 𝒰).2 (N.implies_mem 𝒰 (.gen ⟨(τ, α), rfl⟩))
  have gen : ∀ (ι : Type) [Fintype ι],
      (N.gen 𝒰).approximable_set_matroid_filtration_valuation (Set.range fun q : T × ℝ => (x₀ q.1).step q.2) ι = Set.univ := fun ι _ => gen_is_univ <| by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, ⟨q, rfl⟩, by rw [← isometry_step_commutes _ (hφ Unit), hx₀]⟩
  have inv₀ : rank_invariant_under_action x₀ σ := fun g ι κ _ _ t a α => by
    rw [← hφ, ← hφ, hom_preserves_matrix_step_sub _ (hφ Unit), hom_preserves_matrix_step_sub _ (hφ Unit)]
    simpa only [hx₀] using inv g t a α
  have zero : ∀ g, x₀ (σ g o) = 0 := fun g =>
    (isometry_is_isometry _ (hφ Unit)).injective (by rw [hx₀, ho, finite_strict_complete_distance.isometry_maps_zero_to_zero_matroid_filtration_valuation])
  choose ψ hψ hlg using existence_of_shift_homomorphism inv₀ (by simpa only [one] using zero 1) zero gen
  refine ⟨N.gen 𝒰, N.place_hom_to_valuation 𝒰, hφ, ⟨⟨ψ, fun ι _ S => ?_, fun g h ι _ S => ?_⟩, hlg⟩, x₀, rfl, hx₀,
    fun g τ => step_function_structure_entropy_decomposition_determinant.ext (funext (hψ g τ))⟩
  · refine app_unique_on_generating_set (ψ 1) (ψ := .to_nnreal_instance _) (gen ι) (hlg 1 ι) (fun _ => rfl) ?_ S
    rintro _ ⟨q, rfl⟩
    rw [hψ, one, matroid_structure_entropy_decomposition_determinant_2.Hom.hom_id_app]
  · refine app_unique_on_generating_set (ψ (g * h)) (ψ := (ψ g).comp (ψ h)) (gen ι) (hlg _ ι)
      (fun A => by rw [matroid_structure_entropy_decomposition_determinant_2.Hom.hom_comp_app_hom_submodule_lattice_action_2, hlg, hlg]) ?_ S
    rintro _ ⟨q, rfl⟩
    rw [matroid_structure_entropy_decomposition_determinant_2.Hom.hom_comp_app_hom_submodule_lattice_action_2, hψ, hψ, hψ, mul]
end group_action_on_matroid

variable {p : ℕ} [Fact p.Prime]
abbrev Tag (p : ℕ) [Fact p.Prime] : Type := finsupp_zmod_p p ⊕ {φ : monic_homogeneous_degree_condition p // is_nonzero_vanishing_eventually p φ}

theorem property_preserved_under_g_inverse (g : eventually_basis_fixing_subgroup p) {φ : monic_homogeneous_degree_condition p} (h : is_nonzero_vanishing_eventually p φ) : is_nonzero_vanishing_eventually p (φ ∘ₗ g.1.symm.toLinearMap) := by
  refine ⟨fun e => h.1 (LinearMap.ext fun d => ?_), (h.2.and g.2).mono fun n hn => ?_⟩
  · simpa using LinearMap.congr_fun e (g.1 d)
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, g.1.symm_apply_eq.2 hn.2.symm, hn.1]
theorem scalar_mult_preserves_property_evaluation_maps_and_complement_decomposition {c : ZMod p} (hc : c ≠ 0) {φ : monic_homogeneous_degree_condition p} : is_nonzero_vanishing_eventually p (c • φ) ↔ is_nonzero_vanishing_eventually p φ := by
  simp only [is_nonzero_vanishing_eventually, ne_eq, smul_eq_zero, hc, false_or, LinearMap.smul_apply]
theorem dual_basis_finite_support (i : ℕ) : is_nonzero_vanishing_eventually p (dual_eval_map p i) := by
  refine ⟨fun h => ?_, (eventually_gt_atTop i).mono fun n hn => ?_⟩
  · simpa [dual_eval_map, e] using LinearMap.congr_fun h (e p i)
  · simp [dual_eval_map, e, hn.ne]
theorem is_nonzero_vanishing_eventually_dual_eval_sum : is_nonzero_vanishing_eventually p (dual_eval_map p 0 + dual_eval_map p 1) := by
  refine ⟨fun h => ?_, ((dual_basis_finite_support (p := p) 0).2.and (dual_basis_finite_support (p := p) 1).2).mono fun n hn => ?_⟩
  · simpa [dual_eval_map, e] using LinearMap.congr_fun h (e p 0)
  · rw [LinearMap.add_apply, hn.1, hn.2, add_zero]

def Tag.move (g : eventually_basis_fixing_subgroup p) : Tag p → Tag p
  | .inl d => .inl (g.1 d)
  | .inr φ => .inr ⟨φ.1 ∘ₗ g.1.symm.toLinearMap, property_preserved_under_g_inverse g φ.2⟩

structure compatible_pair_structure {N : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (F : finsupp_zmod_p p → N.F) (H : monic_homogeneous_degree_condition p → N.F) : Prop where
  B_F_zero : F 0 = 0
  inv : rank_invariant_under_action (Sum.elim F fun φ => H φ.1) Tag.move
  F_nnreal_smul : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  H_nnreal_smul : ∀ (c : ZMod p) φ, c ≠ 0 → is_nonzero_vanishing_eventually p φ → H (c • φ) = H φ
  mean : (F (e p 0)).step_mean = 0
  H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (F (e p 0)) (H (dual_eval_map p 0))
  inner_product_zero : inner_product_form (F (e p 0)) (F (e p 1)) = 0
  inner_product_zero_2 : inner_product_form (F (e p 0)) (H (dual_eval_map p 1)) = 0
  orthogonality_eq : inner_product_form (H (dual_eval_map p 0)) (H (dual_eval_map p 1)) = 0
  f_add_d_shifts_under_independent_pair : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  h_entropy_sum_eq : H (dual_eval_map p 0 + dual_eval_map p 1) ⊞₂ H (dual_eval_map p 1) = H (dual_eval_map p 0) ⊞₂ H (dual_eval_map p 1)

open Classical in
theorem compatible_pair_structure.alg_closed_nonempty_root {N : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (hN : N.top_val = 1) {F : finsupp_zmod_p p → N.F} {H : monic_homogeneous_degree_condition p → N.F}
    (h : compatible_pair_structure F H) : ∃ Z : admissible_data_probabilistic_independence_bounds p N, (∀ d, d ≠ 0 → Z.F 1 d = F d) ∧ ∀ φ, is_nonzero_vanishing_eventually p φ → Z.H 1 φ = H φ := by
  obtain ⟨M₀, ι, hι, a, x₀, mass, hx, move⟩ := group_action_realization (σ := Tag.move) (by rintro (d | φ) <;> rfl)
    (by rintro g g' (d | φ) <;> rfl) h.inv (o := .inl 0) fun g => by simpa [Tag.move] using h.B_F_zero
  let H₀ : monic_homogeneous_degree_condition p → M₀.F := fun φ => if hφ : is_nonzero_vanishing_eventually p φ then x₀ (.inr ⟨φ, hφ⟩) else 0
  have h_zero_eq : ∀ {φ} (hφ : is_nonzero_vanishing_eventually p φ), H₀ φ = x₀ (.inr ⟨φ, hφ⟩) := fun hφ => dite_eq_left hφ
  have hF : ∀ d, cone_maps_to_cone ι (hι Unit) (x₀ (.inl d)) = F d := fun d => hx _
  have hH : ∀ {φ}, is_nonzero_vanishing_eventually p φ → cone_maps_to_cone ι (hι Unit) (H₀ φ) = H φ := fun hφ => by rw [h_zero_eq hφ, hx]; rfl
  have inj := (isometry_is_isometry ι (hι Unit)).injective
  have e₀ := dual_basis_finite_support (p := p) 0
  have e₁ := dual_basis_finite_support (p := p) 1
  let X : full_equivalence_data a :=
    { F := fun d => x₀ (.inl d)
      H := H₀
      module_map_equiv := fun g d _ => move g _
      module_map_eq := fun g φ hφ => by rw [h_zero_eq hφ, h_zero_eq (property_preserved_under_g_inverse g hφ), move]; rfl
      F_nnreal_smul := fun c d hc => inj (by rw [hF, hF, h.F_nnreal_smul c d hc])
      H_nnreal_smul := fun c φ hc => by
        by_cases hφ : is_nonzero_vanishing_eventually p φ
        · exact inj (by rw [hH hφ, hH ((scalar_mult_preserves_property_evaluation_maps_and_complement_decomposition hc).2 hφ), h.H_nnreal_smul c φ hc hφ])
        · simp only [H₀, scalar_mult_preserves_property_evaluation_maps_and_complement_decomposition hc, hφ, dite_false]
      mean := by rw [← finite_strict_complete_distance.isometry_preserves_component ι (hι Unit), hF, h.mean]
      H_dominates_image := by rw [← preserves_order_relation ι (hι Unit), hF, hH e₀]; exact h.H_dominates_image
      inner_product_zero := by rw [← finite_strict_complete_distance.preserves_distance_matroid_filtration_valuation ι (hι Unit), hF, hF, h.inner_product_zero]
      inner_product_zero_2 := by rw [← finite_strict_complete_distance.preserves_distance_matroid_filtration_valuation ι (hι Unit), hF, hH e₁, h.inner_product_zero_2]
      orthogonality_eq := by rw [← finite_strict_complete_distance.preserves_distance_matroid_filtration_valuation ι (hι Unit), hH e₀, hH e₁, h.orthogonality_eq]
      f_add_d_shifts_under_independent_pair := inj (by simp only [finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation, hF, h.f_add_d_shifts_under_independent_pair])
      h_entropy_sum_eq := inj (by simp only [finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation, hH e₀, hH e₁, hH is_nonzero_vanishing_eventually_dual_eval_sum, h.h_entropy_sum_eq]) }
  obtain ⟨B⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closed_nonempty_root (mass.trans hN) X
  let Z : admissible_data_probabilistic_independence_bounds p N := ⟨M₀, mass.trans hN, a, X, B, ι, hι⟩
  exact ⟨Z, fun d hd => (Z.F_one_eq_X hd).trans (hF d), fun φ hφ => (Z.H_one_eq_X hφ).trans (hH hφ)⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_tag_submodule
