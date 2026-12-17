module
public import Proofs.independent_subobject_families
public import Proofs.curried_module_flatten
public import Proofs.submodule_invariant_endomorphism
import Proofs.submodule_lattice_preserve

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution
open matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_4 finite_strict_complete_distance
variable {K : Type} [Field K] {ι μ κ : Type} [Fintype ι] [Fintype μ] [Fintype κ]

theorem submodule_factorization {W : Type} [AddCommGroup W] [Module K W] (T : Submodule K (μ → W))
    (hT : ∀ f : Module.End K W, ∀ x ∈ T, (fun i => f (x i)) ∈ T) :
    ∃ (r : ℕ) (t : Matrix μ (Fin r) K) (s : Matrix (Fin r) μ K), s * t = 1 ∧ T = Submodule.map (multiplicative_action_instance W t) ⊤ := by
  classical
  let L : W → (μ → K) →ₗ[K] (μ → W) := fun w => LinearMap.pi fun i => (LinearMap.proj i).smulRight w
  let B := ⨅ w, T.comap (L w)
  let b := Module.finBasis K B
  let t : Matrix μ (Fin (Module.finrank K B)) K := Matrix.of fun i j => (b j : μ → K) i
  have inj : LinearMap.ker (Matrix.toLin' t) = ⊥ := by
    refine LinearMap.ker_eq_bot.2 fun v v' e => b.equivFun.symm.injective (Subtype.ext (funext fun i => ?_))
    simpa [Matrix.mulVec, dotProduct, mul_comm, t] using congrFun e i
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ inj
  refine ⟨_, t, LinearMap.toMatrix' g, by
    rw [← LinearMap.toMatrix'_toLin' t, ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id], ?_⟩
  have hU : ∀ c ∈ B, ∀ w : W, (fun i => c i • w) ∈ Submodule.map (multiplicative_action_instance W t) ⊤ := fun c hc w => by
    refine ⟨fun j => b.repr ⟨c, hc⟩ j • w, trivial, funext fun i => ?_⟩
    have h := congrFun (congrArg Subtype.val (b.sum_repr ⟨c, hc⟩)) i
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simp [mulVec_apply_x, ← h, Finset.sum_smul, smul_smul, t, mul_comm]
  refine le_antisymm (fun x hx => ?_) ?_
  · let E := Submodule.span K (Set.range x)
    have : Module.Finite K E := FiniteDimensional.span_of_finite K (Set.finite_range x)
    let e := Module.finBasis K E
    choose φ hφ using fun k => LinearMap.exists_extend (e.coord k)
    have hx' : x = ∑ k, fun i => φ k (x i) • (e k : W) := funext fun i => by
      have h := congrArg Subtype.val (e.sum_repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      conv_lhs => rw [← h]
      simp [Finset.sum_apply, ← e.coord_apply, ← LinearMap.congr_fun (hφ _)]
    exact hx' ▸ Submodule.sum_mem _ fun k _ => hU _ ((Submodule.mem_iInf _).2 fun w => hT ((φ k).smulRight w) x hx) _
  · rintro _ ⟨y, -, rfl⟩
    convert T.sum_mem (t := Finset.univ) fun j _ => (Submodule.mem_iInf _).1 (b j).2 (y j)
    funext i
    simp [mulVec_apply_x, t, L, Finset.sum_apply]

theorem mem_product_submodule_iff {M : matroid_structure_entropy_decomposition_determinant_4.{0} K} {S : M.Sub ι} {T : M.Sub μ} {x : ι × μ → M.W} :
    x ∈ (S.pair_map_from_product T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  show x ∈ (Sub.iInf_mem_x fun _ => S).1 ∧ x ∈ (Sub.preimage_2 _ (Sub.iInf_mem_x fun _ => T)).1 ↔ _
  refine and_congr Sub.mem_sub_iSup (Sub.mem_preimage_iff_x.trans (Sub.mem_sub_iSup.trans (forall_congr' fun i =>
    iff_of_eq (congrArg (· ∈ T.1) (funext fun k => ?_)))))
  change ∑ q : ι × μ, _ = _
  rw [Finset.sum_eq_single (i, k) (fun q _ h => by simp [Prod.ext_iff] at h ⊢; tauto) (by simp)]
  simp

variable {M : finite_strict_complete_distance.{0} K} {ρ : Type} [Fintype ρ]

open Classical in
def block_diag_matrix_one_point_lattice_measure_convolution (ι : Type) (t : Matrix (μ × κ) ρ K) : Matrix ((ι × μ) × κ) (ι × ρ) K :=
  fun p q => if q.1 = p.1.1 then t (p.1.2, p.2) q.2 else 0

omit [Fintype μ] [Fintype κ] in
theorem matrix_mul_assoc_reindex (t : Matrix (μ × κ) ρ K) (z : ι × ρ → M.W) (i : ι) :
    (fun q : μ × κ => multiplicative_action_instance M.W (block_diag_matrix_one_point_lattice_measure_convolution ι t) z ((i, q.1), q.2)) = multiplicative_action_instance M.W t fun j => z (i, j) := by
  funext q
  simp only [mulVec_apply_x, block_diag_matrix_one_point_lattice_measure_convolution, Fintype.sum_prod_type, ite_smul, zero_smul]
  rw [Finset.sum_eq_single i (fun j _ h => by simp [h]) (by simp)]
  simp

omit [Fintype ι] in
theorem group_action_preserves_subset {A : M.Sub ι} (c : ρ → K) {z : ι → ρ → M.W} (hz : ∀ j, (fun i => z i j) ∈ A.1) :
    (fun i => ∑ j, c j • z i j) ∈ A.1 := by
  convert A.1.sum_mem (t := Finset.univ) fun j _ => A.1.smul_mem (c j) (hz j)
  simp [Finset.sum_apply]

variable [DecidableEq ρ] {t : Matrix (μ × κ) ρ K} {s : Matrix ρ (μ × κ) K}

private theorem left_invertible_matrix_injective {W : Type} [AddCommGroup W] [Module K W] {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq β] {a : Matrix α β K} {c : Matrix β α K} (h : c * a = 1) (x : β → W) (hx : multiplicative_action_instance W a x = 0) :
    x = 0 := by
  rw [← gl_rep_one (R := K) x, ← h, ← witt_matrix_action_mul, hx, map_zero]

theorem flat_product_map_identity (h : s * t = 1) (A : M.Sub ι) {T : (M.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    flat ((diagonal_submodule κ A).pair_map_from_product T) = (Sub.iInf_mem_x fun _ : ρ => A).map (block_diag_matrix_one_point_lattice_measure_convolution ι t) := by
  refine Sub.ext fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨hc, hr⟩ := mem_product_submodule_iff.1 (mem_comap_sum_map_iff.1 hy)
    choose z _ hz using fun i =>
      Sub.mem_map_iff_exists.1 (hT ▸ (mem_comap_sum_map_iff.2 (hr i) : (fun q : μ × κ => y ((i, q.1), q.2)) ∈ (flat T).1))
    refine ⟨fun p => z p.1 p.2, Sub.mem_sub_iSup.2 fun j => ?_, funext fun p => ?_⟩
    · convert group_action_preserves_subset (A := A) (s j) (z := fun i q => y ((i, q.1), q.2)) fun q => diagonal_submodule_mem_iff.1 (hc q.1) q.2
      rw [← gl_rep_one (R := K) (z _), ← h, ← witt_matrix_action_mul, hz]; rfl
    · exact congrFun ((matrix_mul_assoc_reindex t (fun p => z p.1 p.2) p.1.1).trans (hz p.1.1)) (p.1.2, p.2)
  · rintro ⟨z, hz, rfl⟩
    refine mem_comap_sum_map_iff.2 (mem_product_submodule_iff.2 ⟨fun m => diagonal_submodule_mem_iff.2 fun k => ?_, fun i => ?_⟩)
    · convert group_action_preserves_subset (t (m, k)) fun j => Sub.mem_sub_iSup.1 hz j using 1
      exact funext fun i => congrFun (matrix_mul_assoc_reindex t z i) (m, k)
    · have : (fun q : μ × κ => multiplicative_action_instance M.W (block_diag_matrix_one_point_lattice_measure_convolution ι t) z ((i, q.1), q.2)) ∈ (flat T).1 := by
        rw [hT]; exact ⟨_, trivial, (matrix_mul_assoc_reindex t z i).symm⟩
      exact mem_comap_sum_map_iff.1 this

theorem rank_repeated_submodule (ρ : Type) [Fintype ρ] (A : M.Sub ι) :
    theta_log_map (M := M) (Sub.iInf_mem_x fun _ : ρ => A) = Fintype.card ρ * theta_log_map A := by
  simp [rank_of_pi_sub_eq_sum_rank]

theorem card_map_injective_submodule_equiv_and_matrix_3 (t : Matrix μ ι K) (h : ∀ x, multiplicative_action_instance M.W t x = 0 → x = 0) (A : M.Sub ι) :
    theta_log_map (M := M) (A.map t) = theta_log_map A := by
  have e : Sub.preimage_2 t (⊥ : M.Sub μ) = ⊥ := Sub.ext fun x => by
    simpa [Sub.mem_bot_iff_x, Sub.mem_preimage_iff_x] using ⟨h x, fun hx => hx ▸ map_zero _⟩
  rw [rank_map_decomposition t A, e, inf_bot_eq, rank_bot_zero, add_zero]

theorem rank_flat_product_formula (h : s * t = 1) (A : M.Sub ι) {T : (M.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    theta_log_map (M := M) (flat ((diagonal_submodule κ A).pair_map_from_product T)) = Fintype.card ρ * theta_log_map A := by
  rw [flat_product_map_identity h A hT, card_map_injective_submodule_equiv_and_matrix_3 _ (fun z hz => funext fun p => congrFun (left_invertible_matrix_injective h _
    ((matrix_mul_assoc_reindex t z p.1).symm.trans (funext fun q => congrFun hz _))) p.2), rank_repeated_submodule]

theorem rank_map_top_formula (h : s * t = 1) : theta_log_map (M := M) (Sub.map t ⊤) = Fintype.card ρ * M.lift_sum_formula := by
  rw [card_map_injective_submodule_equiv_and_matrix_3 t (left_invertible_matrix_injective h) ⊤, rank_top_formula]

def lift_additivity_formula (M : finite_strict_complete_distance.{0} K) : finite_strict_complete_distance.{0} K := (M.exists_homomorphism_with_evaluation_property (Fin 2)).scale_module (1 / 2) (by norm_num)

theorem rank_halved_under_quadratic_extension (A : (M.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property (Fin 2)).Sub ι) : theta_log_map (M := lift_additivity_formula M) A = theta_log_map (M := M) (flat A) / 2 :=
  (scale_module_volume_scales (M.exists_homomorphism_with_evaluation_property (Fin 2)) (1 / 2) _ A).trans (by rw [flat_commutes]; push_cast; ring)

def linear_map_def (M : finite_strict_complete_distance.{0} K) : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom (lift_additivity_formula M).tomatroid_structure_entropy_decomposition_determinant_4 := lattice_hom_from_flat M.tomatroid_structure_entropy_decomposition_determinant_4 (Fin 2)

theorem rank_preserved_under_base_change (A : M.Sub ι) : theta_log_map (M := lift_additivity_formula M) ((linear_map_def M).app ι A) = theta_log_map A := by
  refine (rank_halved_under_quadratic_extension (M := M) ((linear_map_def M).app ι A)).trans ?_
  show theta_log_map (flat (diagonal_submodule (Fin 2) A)) / 2 = _
  simp [flat_diagonal_submodule_eq, rank_repeated_submodule]

theorem indep_under_quadratic_extension (hM : M.lift_sum_formula = 1) {𝒰 : Set ((lift_additivity_formula M).Sub Unit)}
    (h : ∀ f : Module.End K M.W, ∀ U ∈ 𝒰, U.filter_structure_shift_lift_convexity (f.compLeft (Fin 2))) :
    Indep (Set.range ((linear_map_def M).app Unit)) 𝒰 := by
  intro ι' μ' _ _ S T hS hT
  obtain ⟨A, -, rfl⟩ := lifting_submodule (linear_map_def M) (𝒱 := Set.univ) (𝒰 := Set.range ((linear_map_def M).app Unit))
    (fun U hU => let ⟨V, e⟩ := hU; ⟨V, trivial, e⟩) hS
  obtain ⟨r, t, s, hst, e⟩ := submodule_factorization (flat T).1 fun f x hx =>
    sub_module_closure_inductive.u_range_countable (h f) hT (fun m k => x (m, k)) hx
  have hT' : flat T = Sub.map t ⊤ := Subtype.ext e
  rw [rank_preserved_under_base_change, rank_halved_under_quadratic_extension (M := M) T, rank_halved_under_quadratic_extension (M := M) (((linear_map_def M).app ι' A).pair_map_from_product T)]
  change theta_log_map (flat ((diagonal_submodule (Fin 2) A).pair_map_from_product T)) / 2 = _
  rw [rank_flat_product_formula hst A hT', hT', rank_map_top_formula hst, hM]; ring
end entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution
