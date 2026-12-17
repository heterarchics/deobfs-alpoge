module

public import Proofs.submodule_relation_cauchy
public import Proofs.ultrafilter_limit_selection

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.ultraproduct_pseudo_metric_completeness
universe u
variable {R : Type} [CommRing R] {I : Type} (𝒰 : Ultrafilter I) (M : I → distance_structure_entropy_decomposition_determinant.{u} R)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem tendsto_limUnder_2 (f : I → ℝ≥0∞) : Tendsto f 𝒰 (𝓝 (limUnder (𝒰 : Filter I) f)) :=
  tendsto_nhds_limUnder ⟨_, (𝒰.map f).le_nhds_lim⟩

def limUnder_relation (A B : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_4).Sub ι) : ℝ≥0∞ :=
  limUnder (𝒰 : Filter I) fun i => (M i).rel (matroid_structure_entropy_decomposition_determinant_4.piLift_sections A i) (matroid_structure_entropy_decomposition_determinant_4.piLift_sections B i)

theorem rel_tendsto_limit (S T : ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (limUnder_relation 𝒰 M (matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_algebraic_endomorphism_submodule S) (matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_algebraic_endomorphism_submodule T))) := by
  simpa only [limUnder_relation, matroid_structure_entropy_decomposition_determinant_4.pi_submodule_left_inverse] using tendsto_limUnder_2 𝒰 fun i => (M i).rel (S i) (T i)

private theorem rel_limit_eq {A B : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_4).Sub ι} {a : ℝ≥0∞}
    (h : Tendsto (fun i => (M i).rel (matroid_structure_entropy_decomposition_determinant_4.piLift_sections A i) (matroid_structure_entropy_decomposition_determinant_4.piLift_sections B i)) 𝒰 (𝓝 a)) :
    limUnder_relation 𝒰 M A B = a :=
  tendsto_nhds_unique (tendsto_limUnder_2 𝒰 _) h

private theorem closure_mono_2 {A B : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_4).Sub ι} (h : A ≤ B) :
    matroid_structure_entropy_decomposition_determinant_4.piLift_sections A ≤ matroid_structure_entropy_decomposition_determinant_4.piLift_sections B :=
  matroid_structure_entropy_decomposition_determinant_4.pi_submodule_order_iff.1 (by rwa [matroid_structure_entropy_decomposition_determinant_4.piLift_sections_left_inverse, matroid_structure_entropy_decomposition_determinant_4.piLift_sections_left_inverse])

theorem is_metric_instance : distance_axioms_entropy_decomposition_determinant (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_4) (limUnder_relation 𝒰 M) where
  rel_zero_of_le h := rel_limit_eq 𝒰 M <| tendsto_const_nhds.congr fun i =>
    ((M i).rel_zero_of_le (closure_mono_2 M h i)).symm
  rel_inf_eq_rel A B := by
    rw [← matroid_structure_entropy_decomposition_determinant_4.piLift_sections_left_inverse A, ← matroid_structure_entropy_decomposition_determinant_4.piLift_sections_left_inverse B, ← matroid_structure_entropy_decomposition_determinant_4.pi_submodule_inf]
    simp only [limUnder_relation, matroid_structure_entropy_decomposition_determinant_4.pi_submodule_left_inverse, Pi.inf_apply, distance_structure_entropy_decomposition_determinant.rel_inf_eq_rel]
  rel_add hCB hBA := rel_limit_eq 𝒰 M <| ((tendsto_limUnder_2 𝒰 _).add (tendsto_limUnder_2 𝒰 _)).congr
    fun i => ((M i).rel_add (closure_mono_2 M hCB i) (closure_mono_2 M hBA i)).symm
  rel_map t A B := by
    rw [← matroid_structure_entropy_decomposition_determinant_4.piLift_sections_left_inverse A, ← matroid_structure_entropy_decomposition_determinant_4.piLift_sections_left_inverse B, ← matroid_structure_entropy_decomposition_determinant_4.pi_submodule_map_matrix_algebraic_endomorphism_submodule_3, ← matroid_structure_entropy_decomposition_determinant_4.pi_submodule_comap_matrix_algebraic_endomorphism_submodule_3, ← matroid_structure_entropy_decomposition_determinant_4.pi_submodule_sup]
    simp only [limUnder_relation, matroid_structure_entropy_decomposition_determinant_4.pi_submodule_left_inverse, Pi.sup_apply, distance_structure_entropy_decomposition_determinant.rel_map]

abbrev pre : distance_structure_entropy_decomposition_determinant.{u} R :=
  distance_structure_entropy_decomposition_determinant.of_exists_and_bound (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_4) (limUnder_relation 𝒰 M) (is_metric_instance 𝒰 M)

def sym (N : distance_structure_entropy_decomposition_determinant.{u} R) (A B : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : ℝ≥0∞ := N.rel A B + N.rel B A

theorem sym_triangle_inequality_ultraproduct_pseudo_metric_completeness_3 (N : distance_structure_entropy_decomposition_determinant.{u} R) (A B C : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    sym N A C ≤ sym N A B + sym N B C := by
  unfold sym
  exact (add_le_add (N.rel_triangle_ineq A B C) (N.rel_triangle_ineq C B A)).trans_eq (by ring)

theorem sym_tendsto_limit_ultraproduct_pseudo_metric_completeness_3 (S T : ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    Tendsto (fun i => sym (M i) (S i) (T i)) 𝒰
      (𝓝 (sym (pre 𝒰 M) (matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_algebraic_endomorphism_submodule S) (matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_algebraic_endomorphism_submodule T))) :=
  (rel_tendsto_limit 𝒰 M S T).add (rel_tendsto_limit 𝒰 M T S)

theorem sym_limit_bound_ultraproduct_pseudo_metric_completeness_3 {N : distance_structure_entropy_decomposition_determinant.{u} R} {T : ℕ → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} {B : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι}
    (hB : Tendsto (fun n => sym N (T n) B) atTop (𝓝 0)) {j : ℕ} {δ : ℝ≥0∞}
    (h : ∀ n ≥ j, sym N (T j) (T n) ≤ δ) : sym N (T j) B ≤ δ :=
  ge_of_tendsto (by simpa using (tendsto_const_nhds (x := δ)).add hB) <| eventually_atTop.2
    ⟨j, fun n hn => (sym_triangle_inequality_ultraproduct_pseudo_metric_completeness_3 N _ (T n) _).trans (add_le_add_left (h n hn) _)⟩

theorem approximate_limit_exists_for_bounded_sym {N : distance_structure_entropy_decomposition_determinant.{u} R} (T : ℕ → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) {δ : ℕ → ℝ≥0∞}
    (hδ : Tendsto δ atTop (𝓝 0))
    (m : ℕ∞) (hm : m = ⊤ → N.distance_completeness) (h : ∀ n : ℕ, n < m → ∀ j ≤ n, sym N (T j) (T n) ≤ δ j) :
    ∃ B, ∀ j : ℕ, j < m → sym N (T j) B ≤ δ j := by
  induction m using ENat.recTopCoe with
  | top =>
    obtain ⟨B, hB⟩ := (hm rfl).existence_of_phi_good_function_structure T fun ε hε => by
      obtain ⟨k, hk⟩ := eventually_atTop.1 (hδ.eventually (gt_mem_nhds hε))
      refine ⟨k, fun a ha b hb => ?_⟩
      rcases le_total a b with hab | hab
      · exact le_self_add.trans ((h b (ENat.natCast_lt_top b) a hab).trans (hk a ha).le)
      · exact le_add_self.trans ((h a (ENat.natCast_lt_top a) b hab).trans (hk b hb).le)
    exact ⟨B, fun j _ => sym_limit_bound_ultraproduct_pseudo_metric_completeness_3 hB fun n hn => h n (ENat.natCast_lt_top n) j hn⟩
  | coe k =>
    refine ⟨T (k - 1), fun j hj => ?_⟩
    rw [Nat.cast_lt] at hj
    exact h _ (Nat.cast_lt.2 (by omega)) j (by omega)

theorem approximate_limit_for_product_covered
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).distance_completeness)
    (S : ℕ → ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ n, ∀ j ≤ n, sym (pre 𝒰 M) (matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_algebraic_endomorphism_submodule (S j)) (matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_algebraic_endomorphism_submodule (S n)) < δ j) :
    ∃ B, ∀ j, sym (pre 𝒰 M) (matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_algebraic_endomorphism_submodule (S j)) B ≤ δ j := by
  obtain ⟨s, hs, eval2_homogeneous_scaling_compatible_embedding_lifting⟩ := hc
  have hp : ∀ n, ∀ᶠ i in (𝒰 : Filter I),
      i ∈ s n ∧ ∀ j ∈ Set.Iic n, sym (M i) (S j i) (S n i) ≤ δ j := fun n =>
    Filter.Eventually.and (hs n) <| (Set.finite_Iic n).eventually_all.2 fun j hj =>
      ((sym_tendsto_limit_ultraproduct_pseudo_metric_completeness_3 𝒰 M (S j) (S n)).eventually (gt_mem_nhds (h n j hj))).mono fun _ => le_of_lt
  obtain ⟨m, hm1, exponential_inverse_for_level_two⟩ := ultrafilter_enlargeable_selection 𝒰 _ hp
  choose B hB using fun i => approximate_limit_exists_for_bounded_sym (fun n => S n i) hδ (m i)
    (fun htop => eval2_homogeneous_scaling_compatible_embedding_lifting i fun n => (exponential_inverse_for_level_two i n (htop ▸ ENat.natCast_lt_top n)).1)
    (fun n hn j hj => (exponential_inverse_for_level_two i n hn).2 j hj)
  exact ⟨matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_algebraic_endomorphism_submodule B, fun j => le_of_tendsto (sym_tendsto_limit_ultraproduct_pseudo_metric_completeness_3 𝒰 M (S j) B) <|
    (hm1 (j + 1)).mono fun i hi => hB i j ((Nat.cast_lt.2 (Nat.lt_add_one j)).trans_le hi)⟩

theorem completeness_from_finite_type_approximation {N : distance_structure_entropy_decomposition_determinant.{u} R} {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (pos : ∀ j, 0 < δ j)
    (h : ∀ ι [Fintype ι] (A : ℕ → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι), (∀ n, ∀ j ≤ n, sym N (A j) (A n) < δ j) →
      ∃ B, ∀ j, sym N (A j) B ≤ δ j) : N.distance_completeness := by
  refine distance_structure_entropy_decomposition_determinant.cauchy_implies_property fun ι _ A hA => ?_
  choose ε hε0 hεδ using fun j => exists_between (pos j)
  choose k hk using fun j => hA _ (ENNReal.half_pos (hε0 j).ne')
  have hsym : ∀ j a b, k j ≤ a → k j ≤ b → sym N (A a) (A b) < δ j := fun j a b ha hb =>
    (add_le_add (hk j a ha b hb) (hk j b hb a ha)).trans_lt
      ((ENNReal.add_halves _).trans_lt (hεδ j))
  obtain ⟨K, hK⟩ : ∃ K : ℕ → ℕ, ∀ j n, j ≤ n → k j ≤ K n :=
    ⟨fun n => (Finset.range (n + 1)).sup k,
      fun j n hjn => Finset.le_sup (f := k) (Finset.mem_range.2 (by omega))⟩
  obtain ⟨B, hB⟩ := h ι (fun n => A (K n)) fun n j hjn => hsym j _ _ (hK j j le_rfl) (hK j n hjn)
  refine ⟨B, ENNReal.tendsto_nhds_zero.2 fun e he => ?_⟩
  obtain ⟨j, hj⟩ := ((hδ.add hδ).eventually (gt_mem_nhds (by rwa [add_zero]))).exists
  exact eventually_atTop.2 ⟨k j, fun n hn => (sym_triangle_inequality_ultraproduct_pseudo_metric_completeness_3 N _ (A (K j)) _).trans
    ((add_le_add (hsym j n (K j) hn (hK j j le_rfl)).le (hB j)).trans hj.le)⟩

theorem product_completeness_from_covered
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).distance_completeness) :
    (pre 𝒰 M).distance_completeness :=
  completeness_from_finite_type_approximation ENNReal.tendsto_inv_nat_nhds_zero (fun j => by simp) fun ι _ A hA => by
    simpa only [matroid_structure_entropy_decomposition_determinant_4.piLift_sections_left_inverse] using approximate_limit_for_product_covered 𝒰 M hc (fun n => matroid_structure_entropy_decomposition_determinant_4.piLift_sections (A n))
      ENNReal.tendsto_inv_nat_nhds_zero (by simpa only [matroid_structure_entropy_decomposition_determinant_4.piLift_sections_left_inverse] using hA)

theorem exists_faithful_embedding
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).distance_completeness) :
    ∃ (N : strict_complete_distance.{u} R) (φ : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_4).Hom N.tomatroid_structure_entropy_decomposition_determinant_4),
      (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_4.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_algebraic_endomorphism_submodule S)) (φ.app ι (matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_algebraic_endomorphism_submodule T)))) := by
  obtain ⟨N, φ, hs, hr⟩ := distance_structure_entropy_decomposition_determinant.exists_faithful_embedding (pre 𝒰 M) (product_completeness_from_covered 𝒰 M hc)
  exact ⟨N, φ, hs, fun ι _ S T => hr ι _ _ ▸ rel_tendsto_limit 𝒰 M S T⟩

end entropy_decomposition_determinant.ultraproduct_pseudo_metric_completeness
