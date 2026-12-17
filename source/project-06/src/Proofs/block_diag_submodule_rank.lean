module

public import Proofs.independent_measure_additivity
public import Proofs.curry_submodule_equiv
public import Proofs.submodule_invariance
import Proofs.lattice_valuation_preservation

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution
open matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_2 finite_strict_complete_distance
variable {K : Type} [Field K] {ι μ κ : Type} [Fintype ι] [Fintype μ] [Fintype κ]

theorem stable_submodule_matrix_factorization {W : Type} [AddCommGroup W] [Module K W] (T : Submodule K (μ → W))
    (hT : ∀ f : Module.End K W, ∀ x ∈ T, (fun i => f (x i)) ∈ T) :
    ∃ (r : ℕ) (t : Matrix μ (Fin r) K) (s : Matrix (Fin r) μ K), s * t = 1 ∧ T = Submodule.map (base_tag_true W t) ⊤ := by
  classical
  let B : Submodule K (μ → K) :=
    { carrier := {b | ∀ w : W, (fun i => b i • w) ∈ T}
      add_mem' := fun ha hb w => by simp only [Pi.add_apply, add_smul]; exact T.add_mem (ha w) (hb w)
      zero_mem' := fun w => by simp only [Pi.zero_apply, zero_smul]; exact T.zero_mem
      smul_mem' := fun c _ hb w => by simp only [Pi.smul_apply, smul_assoc]; exact T.smul_mem c (hb w) }
  obtain ⟨g, hg⟩ := B.subtype.exists_leftInverse_of_injective B.ker_subtype
  let e := (Module.finBasis K B).equivFun
  let t := LinearMap.toMatrix' (B.subtype ∘ₗ e.symm.toLinearMap)
  let s := LinearMap.toMatrix' (e.toLinearMap ∘ₗ g)
  have left : ∀ b : B, g b = b := fun b => LinearMap.congr_fun hg b
  have fix : ∀ b ∈ B, (t * s).mulVec b = b := fun b hb => by
    simp [t, s, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, left ⟨b, hb⟩]
  refine ⟨_, t, s, ?_, le_antisymm (fun x hx => ?_) ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    exact congrArg _ (LinearMap.ext fun c => by simp [left])
  · refine ⟨base_tag_true W s x, trivial, funext fun i => ?_⟩
    rw [matrix_apply_mul, ← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
    intro φ
    have := congrFun (fix (fun i => φ (x i)) fun w => hT (φ.smulRight w) x hx) i
    simpa [mulVec_apply_x, sub_eq_zero, Matrix.mulVec, dotProduct] using this
  · rintro _ ⟨y, -, rfl⟩
    rw [show base_tag_true W t y = ∑ ρ, fun i => t i ρ • y ρ from funext fun i => by simp [mulVec_apply_x, Finset.sum_apply]]
    exact T.sum_mem fun ρ _ => (e.symm (Pi.single ρ 1)).2 (y ρ)

theorem tensor_submodule_membership {M : matroid_structure_entropy_decomposition_determinant_2.{0} K} {S : M.Sub ι} {T : M.Sub μ} {x : ι × μ → M.W} :
    x ∈ (S.rel_prod_x T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr Sub.mem_sub_iSup (Sub.mem_sub_comap.trans ?_)
  rw [matrix_vecMul_of_selection_matrix Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact Sub.mem_sub_iSup

variable {M : finite_strict_complete_distance.{0} K} {ρ : Type} [Fintype ρ]

open Classical in
def block_diag_matrix_one_point_lattice_measure_convolution (ι : Type) (t : Matrix (μ × κ) ρ K) : Matrix ((ι × μ) × κ) (ι × ρ) K :=
  fun p q => if q.1 = p.1.1 then t (p.1.2, p.2) q.2 else 0

omit [Fintype μ] [Fintype κ] in
theorem block_diag_mat_vec_mul (t : Matrix (μ × κ) ρ K) (z : ι × ρ → M.W) (i : ι) :
    (fun q : μ × κ => base_tag_true M.W (block_diag_matrix_one_point_lattice_measure_convolution ι t) z ((i, q.1), q.2)) = base_tag_true M.W t fun j => z (i, j) := by
  classical
  funext q
  simp [mulVec_apply_x, block_diag_matrix_one_point_lattice_measure_convolution, Fintype.sum_prod_type, Finset.sum_ite_irrel]

omit [Fintype ι] in
theorem single_col_in_submodule {A : M.Sub ι} (c : ρ → K) {z : ι → ρ → M.W} (hz : ∀ j, (fun i => z i j) ∈ A.1) :
    (fun i => ∑ j, c j • z i j) ∈ A.1 := by
  rw [show (fun i => ∑ j, c j • z i j) = ∑ j, c j • fun i => z i j from funext fun i => by simp [Finset.sum_apply]]
  exact A.1.sum_mem fun j _ => A.1.smul_mem _ (hz j)

variable [DecidableEq ρ] {t : Matrix (μ × κ) ρ K} {s : Matrix ρ (μ × κ) K}

theorem flat_prod_submodule_eq_map (h : s * t = 1) (A : M.Sub ι) {T : (M.tomatroid_structure_entropy_decomposition_determinant_2.shift_instance κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    flat ((curried_copy κ A).rel_prod_x T) = (Sub.Sub_prod fun _ : ρ => A).map (block_diag_matrix_one_point_lattice_measure_convolution ι t) := by
  have row : ∀ y : μ → κ → M.W, y ∈ T.1 ↔ ∃ z, base_tag_true M.W t z = fun q => y q.1 q.2 := fun y => by
    rw [← flat.symm_apply_apply T, flat_symm_mem_iff_uncurried, hT]
    exact ⟨fun ⟨z, _, e⟩ => ⟨z, e⟩, fun ⟨z, e⟩ => ⟨z, trivial, e⟩⟩
  refine Sub.ext fun x => sub_mem_sum_inr.trans (tensor_submodule_membership.trans ⟨fun ⟨col, row_at_label⟩ => ?_, ?_⟩)
  · refine ⟨fun q => base_tag_true M.W s (fun m => x ((q.1, m.1), m.2)) q.2, Sub.mem_sub_iSup.2 fun j => ?_, funext fun q => ?_⟩
    · exact single_col_in_submodule (s j) fun m => curried_copy_mem_iff.1 (col m.1) m.2
    · obtain ⟨z, hz⟩ := (row _).1 (row_at_label q.1.1)
      refine (congrFun (block_diag_mat_vec_mul t _ q.1.1) (q.1.2, q.2)).trans ?_
      change base_tag_true M.W t (base_tag_true M.W s fun m => x ((q.1.1, m.1), m.2)) _ = _
      rw [← hz, matrix_apply_mul s, h, mulVec_one_x, hz]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun m => curried_copy_mem_iff.2 fun k => ?_, fun i => (row _).2 ⟨_, (block_diag_mat_vec_mul t z i).symm⟩⟩
    rw [show (fun i => base_tag_true M.W (block_diag_matrix_one_point_lattice_measure_convolution ι t) z ((i, m), k)) = fun i => ∑ j, t (m, k) j • z (i, j) from
      funext fun i => congrFun (block_diag_mat_vec_mul t z i) (m, k)]
    exact single_col_in_submodule _ (Sub.mem_sub_iSup.1 hz)

theorem rank_repeated_submodule (ρ : Type) [Fintype ρ] (A : M.Sub ι) :
    log_cubed_bound (M := M) (Sub.Sub_prod fun _ : ρ => A) = Fintype.card ρ * log_cubed_bound A := by
  simp [entropy_pi_eq_sum]

theorem rank_map_injective_matrix (t : Matrix μ ι K) (h : ∀ x, base_tag_true M.W t x = 0 → x = 0) (A : M.Sub ι) :
    log_cubed_bound (M := M) (A.map t) = log_cubed_bound A := by
  have ker : A ⊓ Sub.reindex_T t ⊥ = ⊥ := bot_unique fun x hx => h x hx.2
  rw [entropy_map_add_comap t A, ker, val_bot_eq_zero_matroid_filtration_valuation, add_zero]

theorem rank_flat_prod_block_diag (h : s * t = 1) (A : M.Sub ι) {T : (M.tomatroid_structure_entropy_decomposition_determinant_2.shift_instance κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    log_cubed_bound (M := M) (flat ((curried_copy κ A).rel_prod_x T)) = Fintype.card ρ * log_cubed_bound A := by
  rw [flat_prod_submodule_eq_map h A hT, rank_map_injective_matrix, rank_repeated_submodule]
  refine fun z hz => funext fun q => ?_
  have e : base_tag_true M.W t (fun j => z (q.1, j)) = 0 := by rw [← block_diag_mat_vec_mul, hz]; rfl
  have := congrArg (base_tag_true M.W s) e
  rw [matrix_apply_mul, h, mulVec_one_x, map_zero] at this
  exact congrFun this q.2

theorem rank_map_top_eq_card_mul_dim (h : s * t = 1) : log_cubed_bound (M := M) (Sub.map t ⊤) = Fintype.card ρ * M.top_val := by
  rw [rank_map_injective_matrix, val_top_formula]
  intro x hx
  rw [← mulVec_one_x (R := K) x, ← h, mulVec_mul_assoc, hx, map_zero]

def half_module (M : finite_strict_complete_distance.{0} K) : finite_strict_complete_distance.{0} K := (M.shift_instance (Fin 2)).scale_matroid (1 / 2) (by norm_num)

theorem rank_half_module_flat (A : (M.tomatroid_structure_entropy_decomposition_determinant_2.shift_instance (Fin 2)).Sub ι) : log_cubed_bound (M := half_module M) A = log_cubed_bound (M := M) (flat A) / 2 := by
  refine (rank_of_scaled_matroid (M.shift_instance (Fin 2)) _ _ A).trans ?_
  rw [commutes_with_flat]
  push_cast
  ring

def half_module_hom (M : finite_strict_complete_distance.{0} K) : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom (half_module M).tomatroid_structure_entropy_decomposition_determinant_2 := curried_hom M.tomatroid_structure_entropy_decomposition_determinant_2 (Fin 2)

theorem rank_preserved_under_half_module_hom (A : M.Sub ι) : log_cubed_bound (M := half_module M) ((half_module_hom M).app ι A) = log_cubed_bound A := by
  refine (rank_half_module_flat (curried_copy (Fin 2) A)).trans ?_
  rw [flat_curried_copy_eq_const, rank_repeated_submodule]
  simp

theorem indep_half_module_lift (hM : M.top_val = 1) {𝒰 : Set ((half_module M).Sub Unit)}
    (h : ∀ f : Module.End K M.W, ∀ U ∈ 𝒰, U.filter_structure_shift_lift_convexity (f.compLeft (Fin 2))) :
    Indep (Set.range ((half_module_hom M).app Unit)) 𝒰 := by
  intro ι μ _ _ S T hS hT
  obtain ⟨A, -, rfl⟩ := lift_subobject_along_hom (𝒱 := Set.univ) (half_module_hom M) (fun U hU => hU.imp fun _ e => ⟨trivial, e⟩) hS
  obtain ⟨r, t, s, hst, e⟩ := stable_submodule_matrix_factorization (flat (M := M.tomatroid_structure_entropy_decomposition_determinant_2) (κ := Fin 2) T).1
    fun f x hx => hT.upper_range_set_is_closed (h f) _ hx
  have e' : flat (M := M.tomatroid_structure_entropy_decomposition_determinant_2) (κ := Fin 2) T = Sub.map t ⊤ := Subtype.ext e
  rw [rank_preserved_under_half_module_hom, rank_half_module_flat T, e', rank_map_top_eq_card_mul_dim hst, hM]
  refine (rank_half_module_flat ((curried_copy (Fin 2) A).rel_prod_x T)).trans ?_
  rw [rank_flat_prod_block_diag hst A e']
  ring
end entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution
