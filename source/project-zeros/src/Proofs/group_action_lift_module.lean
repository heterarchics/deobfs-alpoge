module

public import Proofs.probabilistic_independence
public import Proofs.submodule_lattice_preserve

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_tag_submodule
open normed_smul_metric_space katet_metric_space finite_strict_complete_distance

section group_action_on_matroid
variable {K : Type} [Field K] {N : finite_strict_complete_distance.{0} K} {Γ T : Type}

def sub_step_sup_def {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) :
    N.Sub κ :=
  ⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled (fun k => t k i) ((x i).step (α i))

theorem hom_commutes_with_weighted_sum {N' : finite_strict_complete_distance.{0} K} (φ : N.tomatroid_structure_entropy_decomposition_determinant_4.Hom N'.tomatroid_structure_entropy_decomposition_determinant_4)
    (h : ∀ A : N.Sub Unit, is_pow_of_succ (M := N') (φ.app Unit A) = is_pow_of_succ A) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) :
    φ.app κ (sub_step_sup_def t x α) = sub_step_sup_def t (fun i => lift_filter_from_submodule φ h (x i)) α := by
  simp only [sub_step_sup_def, finite_strict_complete_distance.app_preserves_supremum_matroid_filtration_valuation_3, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_smul_family, finite_strict_complete_distance.isometry_step_commutes]
def rank_invariant_under_action (x : T → N.F) (σ : Γ → T → T) : Prop :=
  ∀ (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (a : ι → T) (α : ι → ℝ),
    is_pow_of_succ (sub_step_sup_def t (fun i => x (σ g (a i))) α) = is_pow_of_succ (sub_step_sup_def t (fun i => x (a i)) α)

private theorem step_option_elim_commutes {x : T → N.F} {o : T} (ho : x o = 0) (c : Option (T × ℝ)) :
    c.elim ⊤ (fun q => (x q.1).step q.2) = (x (c.elim o Prod.fst)).step (c.elim 0 Prod.snd) := by
  cases c with
  | none => simp [ho, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
  | some q => rfl

theorem exists_hom_from_group_action {x : T → N.F} {σ : Γ → T → T} (inv : rank_invariant_under_action x σ) {o : T} (ho : x o = 0)
    (hσ : ∀ g, x (σ g o) = 0)
    (gen : ∀ (ι : Type) [Fintype ι],
      N.sub_approximation_closure (Set.range fun q : T × ℝ => (x q.1).step q.2) ι = Set.univ) (g : Γ) :
    ∃ ψ : N.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4, (∀ τ α, ψ.app Unit ((x τ).step α) = (x (σ g τ)).step α) ∧
      ∀ (ι : Type) [Fintype ι] (A : N.Sub ι), is_pow_of_succ (M := N) (ψ.app ι A) = is_pow_of_succ A := by
  refine (finite_strict_complete_distance.ultrapower_hom_exists N N (fun c => c.elim ⊤ fun q => (x q.1).step q.2)
    (fun c => c.elim ⊤ fun q => (x (σ g q.1)).step q.2) rfl rfl
    (fun ι _ => Set.eq_univ_of_univ_subset ((gen ι).ge.trans (finite_strict_complete_distance.sub_approximation_closure.mono
      (Set.range_subset_iff.2 fun q => finite_strict_complete_distance.cover_membership_implies_cover_op (.gen ⟨some q, rfl⟩)))))
    fun a t => ?_).imp fun ψ h => ⟨fun τ α => h.1 (some (τ, α)), h.2⟩
  simp only [step_option_elim_commutes ho, step_option_elim_commutes (x := fun τ => x (σ g τ)) (hσ g)]
  exact (inv g t _ _).symm
theorem exists_lifted_module_with_action [Group Γ] {x : T → N.F} {σ : Γ → T → T} (one : ∀ τ, σ 1 τ = τ)
    (mul : ∀ g h τ, σ (g * h) τ = σ g (σ h τ)) (inv : rank_invariant_under_action x σ) {o : T}
    (ho : ∀ g, x (σ g o) = 0) :
    ∃ (M₀ : finite_strict_complete_distance.{0} K) (φ : M₀.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
      (hφ : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), is_pow_of_succ (M := N) (φ.app ι S) = is_pow_of_succ S)
      (a : group_action_on_matroid Γ M₀) (x₀ : T → M₀.F),
      M₀.top_val = N.top_val ∧ (∀ τ, lift_filter_from_submodule φ (hφ Unit) (x₀ τ) = x τ) ∧
        ∀ g τ, a.to_module_map g (x₀ τ) = x₀ (σ g τ) := by
  let 𝒰 : Set (N.Sub Unit) := Set.range fun q : T × ℝ => (x q.1).step q.2
  have hx : ∀ τ, x τ ∈ Set.range (lift_filter_from_submodule (N.place_hom_to_valuation 𝒰) (app_is_homomorphism Unit)) := fun τ => by
    rw [finite_strict_complete_distance.cover_range_characterization]
    exact fun α => finite_strict_complete_distance.cover_membership_implies_cover_op (.gen ⟨(τ, α), rfl⟩)
  choose x₀ hx₀ using hx
  have inv₀ : rank_invariant_under_action x₀ σ := by
    intro g ι κ _ _ t b α
    rw [← app_is_homomorphism κ, ← app_is_homomorphism κ,
      hom_commutes_with_weighted_sum _ (app_is_homomorphism Unit), hom_commutes_with_weighted_sum _ (app_is_homomorphism Unit)]
    simpa only [hx₀] using inv g t b α
  have forall_fintype : ∀ (ι : Type) [Fintype ι],
      (N.gen 𝒰).sub_approximation_closure (Set.range fun q : T × ℝ => (x₀ q.1).step q.2) ι = Set.univ := fun ι _ =>
    finite_strict_complete_distance.gen_generates_universe (Set.forall_mem_range.2 fun q =>
      ⟨_, ⟨q, rfl⟩, congrArg (step_function_structure_entropy_decomposition_determinant.step · q.2) (hx₀ q.1)⟩)
  have h_convolution : ∀ g, x₀ (σ g o) = 0 := fun g =>
    (finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation _ _).injective (by rw [hx₀, ho, finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation])
  have h_basic_proj : x₀ o = 0 := by simpa only [one] using h_convolution 1
  choose ψ hψ transitive_via using fun g => exists_hom_from_group_action inv₀ h_basic_proj h_convolution forall_fintype g
  have house_one_le_one_house_function_and_theta_polynomials : ψ 1 = matroid_structure_entropy_decomposition_determinant_4.Hom.pred_dom_toNNReal _ := finite_strict_complete_distance.hom_ext_on_generators forall_fintype (transitive_via 1) (finite_strict_complete_distance.preserves_length.pred_dom_toNNReal _)
    (Set.forall_mem_range.2 fun q => by simp only [hψ, one, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_id_app])
  have hmul : ∀ g h, ψ (g * h) = (ψ g).comp (ψ h) := fun g h =>
    finite_strict_complete_distance.hom_ext_on_generators forall_fintype (transitive_via _) (finite_strict_complete_distance.preserves_length.comp (transitive_via h) (transitive_via g))
      (Set.forall_mem_range.2 fun q => by simp only [matroid_structure_entropy_decomposition_determinant_4.Hom.hom_comp_app_hom_submodule_lattice_action_3, hψ, mul])
  exact ⟨N.gen 𝒰, N.place_hom_to_valuation 𝒰, app_is_homomorphism,
    ⟨⟨ψ, fun _ _ _ => by rw [house_one_le_one_house_function_and_theta_polynomials, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_id_app], fun _ _ _ _ _ => by rw [hmul, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_comp_app_hom_submodule_lattice_action_3]⟩,
      transitive_via⟩, x₀, app_is_homomorphism.top_val.symm, hx₀,
    fun g τ => step_function_structure_entropy_decomposition_determinant.ext (funext fun α => hψ g τ α)⟩
end group_action_on_matroid

variable {p : ℕ} [Fact p.Prime]
abbrev Tag (p : ℕ) [Fact p.Prime] : Type := finsupp_zmod_p p ⊕ {φ : witt_vector_height_bounds p // is_nonzero_vanishing_eventually p φ}

theorem property_preserved_under_composition_evaluation_maps_and_complement_decomposition (g : eventually_basis_fixing_subgroup p) {φ : witt_vector_height_bounds p} (h : is_nonzero_vanishing_eventually p φ) :
    is_nonzero_vanishing_eventually p (φ ∘ₗ g.1.symm.toLinearMap) := by
  have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
  refine ⟨fun h0 => h.1 (LinearMap.ext fun v => ?_), ?_⟩
  · simpa using LinearMap.congr_fun h0 (g.1 v)
  · filter_upwards [h.2, hg] with n hn hn'
    simp [g.1.symm_apply_eq.2 hn'.symm, hn]
theorem property_invariant_under_scalar {c : ZMod p} (hc : c ≠ 0) {φ : witt_vector_height_bounds p} :
    is_nonzero_vanishing_eventually p (c • φ) ↔ is_nonzero_vanishing_eventually p φ := by
  simp [is_nonzero_vanishing_eventually, hc]
theorem basis_vector_is_finite_support (i : ℕ) : is_nonzero_vanishing_eventually p (dual_eval_map p i) := by
  refine ⟨fun h => by simpa [dual_eval_map, e] using LinearMap.congr_fun h (e p i),
    eventually_atTop.2 ⟨i + 1, fun n hn => by
      simp [dual_eval_map, e, Finsupp.single_apply, show n ≠ i by omega]⟩⟩
theorem sum_of_two_basis_elements_satisfies_property : is_nonzero_vanishing_eventually p (dual_eval_map p 0 + dual_eval_map p 1) := by
  refine ⟨fun h => by simpa [dual_eval_map, e, Finsupp.single_apply] using LinearMap.congr_fun h (e p 0),
    eventually_atTop.2 ⟨2, fun n hn => by
      simp [dual_eval_map, e, Finsupp.single_apply, show n ≠ 0 by omega, show n ≠ 1 by omega]⟩⟩
def Tag.move (g : eventually_basis_fixing_subgroup p) : Tag p → Tag p
  | .inl d => .inl (g.1 d)
  | .inr φ => .inr ⟨φ.1 ∘ₗ g.1.symm.toLinearMap, property_preserved_under_composition_evaluation_maps_and_complement_decomposition g φ.2⟩

private theorem move_identity (τ : Tag p) : Tag.move 1 τ = τ := by
  cases τ <;> rfl

private theorem move_mul (g h : eventually_basis_fixing_subgroup p) (τ : Tag p) :
    Tag.move (g * h) τ = Tag.move g (Tag.move h τ) := by
  cases τ <;> rfl

structure compatible_pair_structure {N : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (F : finsupp_zmod_p p → N.F) (H : witt_vector_height_bounds p → N.F) : Prop where
  B_F_zero_is_zero : F 0 = 0
  inv : rank_invariant_under_action (Sum.elim F fun φ => H φ.1) Tag.move
  f_map_smul : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  h_map_smul : ∀ (c : ZMod p) φ, c ≠ 0 → is_nonzero_vanishing_eventually p φ → H (c • φ) = H φ
  mean : (F (e p 0)).step_mean = 0
  top_relation : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (F (e p 0)) (H (dual_eval_map p 0))
  inner_product_zero : inner_product_form (F (e p 0)) (F (e p 1)) = 0
  inner_product_zero_3 : inner_product_form (F (e p 0)) (H (dual_eval_map p 1)) = 0
  orthogonality_eq : inner_product_form (H (dual_eval_map p 0)) (H (dual_eval_map p 1)) = 0
  f_add_indep_swap : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  h_entropy_sum_eq : H (dual_eval_map p 0 + dual_eval_map p 1) ⊞₂ H (dual_eval_map p 1) = H (dual_eval_map p 0) ⊞₂ H (dual_eval_map p 1)

open Classical in
theorem compatible_pair_structure.exists_zero_extension {N : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (hN : N.top_val = 1) {F : finsupp_zmod_p p → N.F}
    {H : witt_vector_height_bounds p → N.F} (h : compatible_pair_structure F H) :
    ∃ Z : admissible_data_probabilistic_independence_bounds p N, (∀ d, d ≠ 0 → Z.F 1 d = F d) ∧ ∀ φ, is_nonzero_vanishing_eventually p φ → Z.H 1 φ = H φ := by
  obtain ⟨M₀, j, hj, a, x₀, hm, hx, ha⟩ :=
    @exists_lifted_module_with_action (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) _ N (eventually_basis_fixing_subgroup p) (Tag p) _ (Sum.elim F fun φ => H φ.1) Tag.move
      move_identity move_mul       h.inv (.inl 0) fun g => by simp [Tag.move, h.B_F_zero_is_zero]
  have inj := (finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation j (hj Unit)).injective
  have I : ∀ τ τ', inner_product_form (x₀ τ) (x₀ τ') =
      inner_product_form (Sum.elim F (fun φ => H φ.1) τ) (Sum.elim F (fun φ => H φ.1) τ') :=
    fun τ τ' => by rw [← finite_strict_complete_distance.preserves_inner_product j (hj Unit), hx, hx]
  let X : full_equivalence_data a :=
    { F := fun d => x₀ (.inl d)
      H := fun ψ => if hψ : is_nonzero_vanishing_eventually p ψ then x₀ (.inr ⟨ψ, hψ⟩) else 0
      module_map_equiv := fun g d _ => ha g (.inl d)
      module_map_eq := fun g ψ hψ => by simp only [dif_pos hψ, dif_pos (property_preserved_under_composition_evaluation_maps_and_complement_decomposition g hψ)]; exact ha g _
      f_map_smul := fun c d hc => inj (by rw [hx, hx]; exact h.f_map_smul c d hc)
      h_map_smul := fun c ψ hc => by
        by_cases hψ : is_nonzero_vanishing_eventually p ψ
        · simp only [dif_pos hψ, dif_pos ((property_invariant_under_scalar hc).2 hψ)]
          exact inj (by rw [hx, hx]; exact h.h_map_smul c ψ hc hψ)
        · simp only [dif_neg hψ, dif_neg (mt (property_invariant_under_scalar hc).1 hψ)]
      mean := by rw [← finite_strict_complete_distance.preserves_valuation j (hj Unit), hx]; exact h.mean
      top_relation := by
        simp only [dif_pos (basis_vector_is_finite_support 0)]
        rw [← finite_strict_complete_distance.preserves_adjacency j (hj Unit), hx, hx]; exact h.top_relation
      inner_product_zero := (I _ _).trans h.inner_product_zero
      inner_product_zero_3 := by simp only [dif_pos (basis_vector_is_finite_support 1)]; exact (I _ _).trans h.inner_product_zero_3
      orthogonality_eq := by
        simp only [dif_pos (basis_vector_is_finite_support 0), dif_pos (basis_vector_is_finite_support 1)]
        exact (I _ _).trans h.orthogonality_eq
      f_add_indep_swap := inj (by simp only [finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation, hx]; exact h.f_add_indep_swap)
      h_entropy_sum_eq := by
        simp only [dif_pos sum_of_two_basis_elements_satisfies_property, dif_pos (basis_vector_is_finite_support 0), dif_pos (basis_vector_is_finite_support 1)]
        exact inj (by simp only [finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation, hx]; exact h.h_entropy_sum_eq) }
  have hm₀ : M₀.top_val = 1 := hm.trans hN
  obtain ⟨B⟩ := probabilistic_independence_bounds.exists_zero_extension hm₀ X
  exact ⟨⟨M₀, hm₀, a, X, B, j, hj⟩, fun d hd => (admissible_data_probabilistic_independence_bounds.F_one_d_eq _ hd).trans (hx (.inl d)),
    fun ψ hψ => (admissible_data_probabilistic_independence_bounds.h_at_one_decomposition _ hψ).trans ((congrArg _ (dif_pos hψ)).trans (hx _))⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_tag_submodule
