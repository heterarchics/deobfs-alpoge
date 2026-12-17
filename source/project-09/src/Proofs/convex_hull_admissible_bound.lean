module

public import Proofs.tensor_complexity_fisher_info
import Proofs.convex_set_approximation
import Proofs.information_range_bounds
import Proofs.tensor_multilinear_split

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

def convex_hull_of_map (y : V → euclidean_plane) : Set euclidean_plane := convexHull ℝ (Set.range y)

def mem_convex_hull_of_map (y : V → euclidean_plane) (v : V) : convex_hull_of_map y := ⟨y v, subset_convexHull ℝ _ ⟨v, rfl⟩⟩

def admissible_family_condition (R : Set euclidean_plane) (K : B → Set euclidean_plane) : Prop :=
  ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b) ∧ K b ⊆ R

def good_sequence_properties (F : Flat) {R : Set euclidean_plane} {G : ℝ} (K : B → Set euclidean_plane) (ψ : entropy_function_axioms R B G) : Prop :=
  ψ.derivation_extension_property_derivation_valuation_extension F.tovaluation_class_entropy_decomposition_determinant_2 Subtype.val id ∧
    ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), (∀ a, (pos a : euclidean_plane) ∈ K b) → ψ.I b pos ≤ mean_width (K b)

def product_over_j (F : Flat) (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (y : V → euclidean_plane) (K : B → Set euclidean_plane) : ℝ :=
  sInf {r | ∃ ψ : entropy_function_axioms (convex_hull_of_map y) B (Flat.eval_subst_valuation y), good_sequence_properties F K ψ ∧ r = ψ.val T (mem_convex_hull_of_map y)}

variable (F : Flat) {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} {y : V → euclidean_plane}

omit [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] in
private theorem range_of_fiber_composition {R : Set euclidean_plane} (node : A → B) (pos : A → R) (b : B) :
    Set.range (Subtype.val ∘ fun a : {a // node a = b} => pos a) = node_preimage_positions node (Subtype.val ∘ pos) b :=
  (Set.image_eq_range (Subtype.val ∘ pos) {a | node a = b}).symm

theorem convex_hull_satisfies_bound {R : Set euclidean_plane} {G : ℝ} (hG : 0 < G) {ψ : entropy_function_axioms R B G} (h : ψ.derivation_extension_property_derivation_valuation_extension F.tovaluation_class_entropy_decomposition_determinant_2 Subtype.val id)
    {node : A → B} (hn : Function.Surjective node) (pos : A → R)
    (hI : ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ mean_width (node_preimage_positions node (Subtype.val ∘ pos) b)) :
    good_sequence_properties F (fun b => convexHull ℝ (node_preimage_positions node (Subtype.val ∘ pos) b)) ψ := by
  refine ⟨h, fun b A' _ _ pos' hp => ?_⟩
  have kernel_nonzero : Nonempty {a // node a = b} := ⟨⟨_, (hn b).choose_spec⟩⟩
  have hfin : (node_preimage_positions node (Subtype.val ∘ pos) b).Finite := (Set.toFinite _).image _
  have h_bounded_bound := convex_approximation_information_bounds.information_bounded_set_bound_convex_approximation_information_bounds_2 hG h b (isBounded_convexHull.2 hfin.isBounded) pos' hp
    (fun a : {a // node a = b} => pos a) fun a => subset_convexHull ℝ _ ⟨a, a.2, rfl⟩
  rw [range_of_fiber_composition] at h_bounded_bound
  linarith [hI b]

theorem good_sequence_properties.bound_implies_inequality {R : Set euclidean_plane} {G : ℝ} (hG : 0 < G) {K : B → Set euclidean_plane} {ψ : entropy_function_axioms R B G} (h : good_sequence_properties F K ψ)
    (h0 : T ≠ 0) (y : V → R) (node : A → B) (pos : A → R) (hp : ∀ a, (pos a : euclidean_plane) ∈ K (node a)) :
    bounded_entropy_condition F.tovaluation_class_entropy_decomposition_determinant_2 T (Subtype.val ∘ y) node (Subtype.val ∘ pos) (ψ.val T y) fun b => mean_width (K b) := by
  intro M _ graded_module_and_diophantine_approximation u θ kernel_nonzero
  rw [← Sum.comp_elim, ← h.1]
  refine (ψ.complexity_monotone_under_map _ _ u θ).trans ?_
  rw [Function.id_comp, ψ.complexity_additive_formula hG h0 y node pos graded_module_and_diophantine_approximation (convex_approximation_information_bounds.nonempty_fiber_of_nonzero_sum kernel_nonzero)]
  refine add_le_add le_rfl (sum_le_sum fun b _ => ?_)
  exact mul_le_mul_of_nonneg_right (h.2 b _ _ fun ⟨a, ha⟩ => ha ▸ hp a) (Real.log_natCast_nonneg _)

private theorem good_sequence_properties.mono {R : Set euclidean_plane} {G : ℝ} (hG : 0 < G) {K K' : B → Set euclidean_plane} {ψ : entropy_function_axioms R B G} (h : good_sequence_properties F K ψ)
    (hK : admissible_family_condition R K) (hK' : admissible_family_condition R K') (k_subset_k' : ∀ b, K b ⊆ K' b) : good_sequence_properties F K' ψ := by
  classical
  refine ⟨h.1, fun b A _ _ pos hp => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨S, hS, hSK, hV⟩ := diameter_finite_set_approx (hK b).2.1.isBounded (hK b).1 hε
  have kernel_nonzero : Nonempty S := hS.coe_sort
  let pos' : S → R := fun p => ⟨p, (hK b).2.2.2 (hSK p.2)⟩
  have h_bounded_bound := convex_approximation_information_bounds.information_bounded_set_bound_convex_approximation_information_bounds_2 hG h.1 b (hK' b).2.1.isBounded pos hp pos' fun p => k_subset_k' b (hSK p.2)
  rw [show Set.range (Subtype.val ∘ pos') = S from Subtype.range_val] at h_bounded_bound
  linarith [h.2 b S pos' fun p => hSK p.2]

private theorem ultrafilter_limit_exists_indexed_norm_entropy_fiber_3 {R : Set euclidean_plane} {G : ℝ} (hG : 0 < G) (𝒰 : Ultrafilter ℕ) (Ψ : ℕ → entropy_function_axioms R B G)
    (hΨ : ∀ i, (Ψ i).derivation_extension_property_derivation_valuation_extension F.tovaluation_class_entropy_decomposition_determinant_2 Subtype.val id) {K : B → Set euclidean_plane}
    (hI : ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), (∀ a, (pos a : euclidean_plane) ∈ K b) →
      ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).I b pos ≤ mean_width (K b) + ε)
    (y : V → R) {s : ℝ} (hs : ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).val T y ≤ s + ε) :
    ∃ ψ : entropy_function_axioms R B G, good_sequence_properties F K ψ ∧ ψ.val T y ≤ s := by
  obtain ⟨ψ, hψ⟩ := entropy_function_axioms.full_limit_construction hG 𝒰 Ψ
  refine ⟨ψ, ⟨fun S y' => ?_, fun b A _ _ pos hp => ?_⟩, ?_⟩
  · exact tendsto_nhds_unique (hψ _ _) (tendsto_const_nhds.congr fun i => (hΨ i S y').symm)
  · exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto ((hψ _ _).div_const _) (hI b A pos hp ε hε)
  · exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto (hψ _ _) (hs ε hε)

private theorem hyperfilter_reciprocal_tends_to_zero {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in (hyperfilter ℕ : Filter ℕ), 1 / ((i : ℝ) + 1) ≤ ε :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_le_nhds hε)).filter_mono
    (Nat.hyperfilter_le_atTop)

theorem infimum_is_lower_bound {K : B → Set euclidean_plane} {ψ : entropy_function_axioms (convex_hull_of_map y) B (Flat.eval_subst_valuation y)} (h : good_sequence_properties F K ψ) :
    product_over_j F T y K ≤ ψ.val T (mem_convex_hull_of_map y) :=
  csInf_le ⟨0, by rintro _ ⟨ψ', -, rfl⟩; exact ψ'.nonneg_s _ _⟩ ⟨ψ, h, rfl⟩

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
private theorem constant_family_is_admissible [Nonempty V] : admissible_family_condition (convex_hull_of_map y) fun _ : B => convex_hull_of_map y := fun _ =>
  ⟨(Set.range_nonempty y).mono (subset_convexHull ℝ _), (Set.finite_range y).isCompact_convexHull ℝ,
    convex_convexHull ℝ _, subset_rfl⟩

omit [DecidableEq V] in
private theorem positive_flat_implies_nonempty (hy : 0 < Flat.eval_subst_valuation y) : Nonempty V := by
  by_contra hV
  rw [not_nonempty_iff] at hV
  rw [Subsingleton.elim y fun _ => 0, length_constant_map_zero] at hy
  exact lt_irrefl _ hy

omit [DecidableEq V] in
private theorem flat_bound_via_lifting (pos : A → convex_hull_of_map y) : F.g (Subtype.val ∘ pos) ≤ Flat.eval_subst_valuation y := by
  rw [convex_approximation_information_bounds.flat_g_equals_measure_range, ← schmidt_bound_equals_mean_width_of_range]
  exact convex_hull_monotone_indexed_norm_entropy_fiber_2 _ _ fun a => (pos a).2

section
variable (h0 : T ≠ 0) (hy : 0 < Flat.eval_subst_valuation y)
include h0 hy

private theorem exists_partition_with_val_bound (node : A → B) (pos : A → convex_hull_of_map y) {s : ℝ} {r : B → ℝ}
    (h : ∀ n : ℕ, bounded_entropy_condition F.tovaluation_class_entropy_decomposition_determinant_2 (T.power_2 n) y node (Subtype.val ∘ pos) (n * s) r) :
    ∃ ψ : entropy_function_axioms (convex_hull_of_map y) B (Flat.eval_subst_valuation y), ψ.derivation_extension_property_derivation_valuation_extension F.tovaluation_class_entropy_decomposition_determinant_2 Subtype.val id ∧ ψ.val T (mem_convex_hull_of_map y) ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b :=
  have := positive_flat_implies_nonempty hy
  existence_bounded_character_product F.tovaluation_class_entropy_decomposition_determinant_2 Subtype.val hy (fun _ _ _ => flat_bound_via_lifting F) h0 (mem_convex_hull_of_map y) node pos s r h

private theorem exists_partition_for_cover {K : B → Set euclidean_plane} (hK : admissible_family_condition (convex_hull_of_map y) K) :
    ∃ ψ : entropy_function_axioms (convex_hull_of_map y) B (Flat.eval_subst_valuation y), good_sequence_properties F K ψ := by
  choose c hc using fun b => (hK b).1
  let pos : B → convex_hull_of_map y := fun b => ⟨c b, (hK b).2.2.2 (hc b)⟩
  obtain ⟨C, -, hC⟩ := convex_approximation_information_bounds.linear_bound_exists F.tovaluation_class_entropy_decomposition_determinant_2 T y c
  obtain ⟨ψ, hψ, -, hI⟩ := exists_partition_with_val_bound F h0 hy id pos (hC B id)
  refine ⟨ψ, hψ, fun b A _ _ pos' hp => ?_⟩
  have kernel_nonzero : Nonempty {a // id a = b} := ⟨⟨b, rfl⟩⟩
  have h_bounded_bound := convex_approximation_information_bounds.information_bounded_set_bound_convex_approximation_information_bounds_2 hy hψ b (hK b).2.1.isBounded pos' hp (fun a : {a // id a = b} => pos a)
    fun ⟨a, ha⟩ => ha ▸ hc a
  have hV := diameter_nonneg_indexed_norm_entropy_fiber (Set.finite_range (Subtype.val ∘ fun a : {a // id a = b} => pos a)).isBounded
  have hI0 : ψ.I b (fun a : {a // id a = b} => pos a) ≤ 0 := hI b
  linarith

theorem existence_of_optimal_center {K : B → Set euclidean_plane} (hK : admissible_family_condition (convex_hull_of_map y) K) :
    ∃ ψ : entropy_function_axioms (convex_hull_of_map y) B (Flat.eval_subst_valuation y), good_sequence_properties F K ψ ∧ ψ.val T (mem_convex_hull_of_map y) = product_over_j F T y K := by
  obtain ⟨h_iso_2, h_partition_cover⟩ := exists_partition_for_cover F h0 hy hK
  have hseq : ∀ i : ℕ, ∃ ψ : entropy_function_axioms (convex_hull_of_map y) B (Flat.eval_subst_valuation y), good_sequence_properties F K ψ ∧
      ψ.val T (mem_convex_hull_of_map y) < product_over_j F T y K + 1 / ((i : ℝ) + 1) := fun i => by
    obtain ⟨_, ⟨ψ, hψ, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (s := {r | ∃ ψ : entropy_function_axioms (convex_hull_of_map y) B (Flat.eval_subst_valuation y),
      good_sequence_properties F K ψ ∧ r = ψ.val T (mem_convex_hull_of_map y)}) ⟨_, h_iso_2, h_partition_cover, rfl⟩ (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
    exact ⟨ψ, hψ, hlt⟩
  choose Ψ hΨ complex_sign_to_zmod2 using hseq
  obtain ⟨ψ, hψ, hle⟩ := ultrafilter_limit_exists_indexed_norm_entropy_fiber_3 F (T := T) (K := K) hy (hyperfilter ℕ) Ψ (fun i => (hΨ i).1)
    (fun b A _ _ pos hp ε hε => Eventually.of_forall fun i => by linarith [(hΨ i).2 b A pos hp]) (mem_convex_hull_of_map y)
    (s := product_over_j F T y K) fun ε hε => (hyperfilter_reciprocal_tends_to_zero hε).mono fun i hi => by linarith [complex_sign_to_zmod2 i]
  exact ⟨ψ, hψ, hle.antisymm (infimum_is_lower_bound F hψ)⟩

theorem optimal_value_antitone_in_cover {K K' : B → Set euclidean_plane} (hK : admissible_family_condition (convex_hull_of_map y) K) (hK' : admissible_family_condition (convex_hull_of_map y) K')
    (h : ∀ b, K b ⊆ K' b) : product_over_j F T y K' ≤ product_over_j F T y K := by
  obtain ⟨ψ, hψ, complex_sign_to_zmod2⟩ := existence_of_optimal_center F h0 hy hK
  exact complex_sign_to_zmod2 ▸ infimum_is_lower_bound F (hψ.mono F hy hK hK' h)

theorem exists_approximation_below_optimal {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧
    (T.power_2 ν).weighted_sum_eval_weighted_sum_operations u θ ≠ 0 ∧
    ν * (product_over_j F T y (fun _ => convex_hull_of_map y) - ε) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant ((T.power_2 ν).weighted_sum_eval_weighted_sum_operations u θ) y) := by
  by_contra hcon
  push Not at hcon
  have hV := positive_flat_implies_nonempty hy
  have cubic_diophantine_bound_for_helper_fn := convex_approximation_information_bounds.valuation_degree_bound_convex_approximation_information_bounds F.tovaluation_class_entropy_decomposition_determinant_2 y fun ν hν u θ hθ kernel_nonzero => (hcon ν hν u θ hθ kernel_nonzero).le
  let pos : B × V → convex_hull_of_map y := fun a => mem_convex_hull_of_map y a.2
  obtain ⟨ψ, hψ, complex_sign_to_zmod2, hI⟩ := exists_partition_with_val_bound F h0 hy Prod.fst pos fun n =>
    convex_approximation_information_bounds.bound_via_structured_sum F.tovaluation_class_entropy_decomposition_determinant_2 y Prod.fst (Subtype.val ∘ pos)
      (Sum.comp_elim Subtype.val (mem_convex_hull_of_map y) pos ▸ flat_bound_via_lifting F (Sum.elim (mem_convex_hull_of_map y) pos)) (cubic_diophantine_bound_for_helper_fn n)
  have h_node_preimage : ∀ b, node_preimage_positions Prod.fst (Subtype.val ∘ pos) b = Set.range y := fun b =>
    Set.ext fun p => ⟨fun ⟨a, _, h⟩ => ⟨a.2, h⟩, fun ⟨v, h⟩ => ⟨(b, v), rfl, h⟩⟩
  have hadm := convex_hull_satisfies_bound F hy hψ Prod.fst_surjective pos fun b => by
    rw [h_node_preimage, ← schmidt_bound_equals_mean_width_of_range]
    exact hI b
  simp only [h_node_preimage] at hadm
  have hle : product_over_j F T y (fun _ => convex_hull_of_map y) ≤ ψ.val T (mem_convex_hull_of_map y) := infimum_is_lower_bound F hadm
  linarith

private theorem diagonalize_cover_sequence {L : B → Set euclidean_plane} (hL : admissible_family_condition (convex_hull_of_map y) L) (has_unit_determinant_submatrix : ℕ → B → Set euclidean_plane)
    (hKs : ∀ i, admissible_family_condition (convex_hull_of_map y) (has_unit_determinant_submatrix i)) (hsub : ∀ i b, has_unit_determinant_submatrix i b ⊆ L b) {s m : ℝ}
    (hs : ∀ i : ℕ, product_over_j F T y (has_unit_determinant_submatrix i) ≤ s + 1 / ((i : ℝ) + 1))
    (hm : ∀ i : ℕ, ∑ b, mean_width (has_unit_determinant_submatrix i b) ≤ m + 1 / ((i : ℝ) + 1)) :
    ∃ K, admissible_family_condition (convex_hull_of_map y) K ∧ (∀ b, K b ⊆ L b) ∧ product_over_j F T y K ≤ s ∧ ∑ b, mean_width (K b) ≤ m := by
  choose K hK box_extension_bound using fun b => convex_approximation_information_bounds.ultrafilter_limit_of_convex_compact_sets (hyperfilter ℕ) (hL b).2.1 (fun i => has_unit_determinant_submatrix i b) fun i =>
    ⟨(hKs i b).1, (hKs i b).2.1, (hKs i b).2.2.1, hsub i b⟩
  refine ⟨K, fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1, (hK b).2.2.2.trans (hL b).2.2.2⟩,
    fun b => (hK b).2.2.2, ?_, ?_⟩
  · choose Ψ hΨ complex_sign_to_zmod2 using fun i => existence_of_optimal_center F h0 hy (hKs i)
    refine (ultrafilter_limit_exists_indexed_norm_entropy_fiber_3 F (T := T) (K := K) hy (hyperfilter ℕ) Ψ (fun i => (hΨ i).1)
      (fun b A _ _ pos hp ε hε => ?_) (mem_convex_hull_of_map y) (s := s) fun ε hε => (hyperfilter_reciprocal_tends_to_zero hε).mono fun i hi => by
        linarith [complex_sign_to_zmod2 i, hs i]).elim fun ψ hψ => (infimum_is_lower_bound F hψ.1).trans hψ.2
    have hc : 0 < Real.pi + Fintype.card A := by positivity
    filter_upwards [box_extension_bound b _ (div_pos hε hc)] with i hi
    choose q hq hd using fun a => hi.1 _ (hp a)
    have h1 := convex_approximation_information_bounds.psi_lipschitz_bound hy (hΨ i).1 b pos (fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩) hd
    have h2 := (hΨ i).2 b A (fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩) hq
    have h3 := diameter_approx_bound_indexed_norm_entropy_fiber_2 (hK b).2.1.isBounded (div_pos hε hc).le hi.2
    have h4 := mul_div_cancel₀ ε hc.ne'
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hc : 0 < 1 + Fintype.card B * Real.pi := by positivity
    have hδ := div_pos hε hc
    obtain ⟨i, hi, h_exists_index⟩ := ((hyperfilter_reciprocal_tends_to_zero hδ).and (eventually_all.2 fun b => box_extension_bound b _ hδ)).exists
    have h1 := sum_le_sum fun b (_ : b ∈ univ) => diameter_approx_bound_indexed_norm_entropy_fiber_2 (hKs i b).2.1.isBounded hδ.le (h_exists_index b).1
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h1
    have h2 := mul_div_cancel₀ ε hc.ne'
    linarith [hm i]

private theorem exists_minimal_measure_cover : ∃ K : B → Set euclidean_plane, admissible_family_condition (convex_hull_of_map y) K ∧
    product_over_j F T y K ≤ product_over_j F T y (fun _ => convex_hull_of_map y) ∧ ∀ K' : B → Set euclidean_plane, admissible_family_condition (convex_hull_of_map y) K' →
      product_over_j F T y K' ≤ product_over_j F T y (fun _ => convex_hull_of_map y) → ∑ b, mean_width (K b) ≤ ∑ b, mean_width (K' b) := by
  have hV := positive_flat_implies_nonempty hy
  let D : Set ℝ := {r | ∃ K : B → Set euclidean_plane, admissible_family_condition (convex_hull_of_map y) K ∧
    product_over_j F T y K ≤ product_over_j F T y (fun _ => convex_hull_of_map y) ∧ r = ∑ b, mean_width (K b)}
  have kernel_nonzero : D.Nonempty := ⟨_, _, constant_family_is_admissible, le_rfl, rfl⟩
  have hbdd : BddBelow D := ⟨0, by
    rintro _ ⟨K, hK, -, rfl⟩
    exact sum_nonneg fun b _ => diameter_nonneg_indexed_norm_entropy_fiber (hK b).2.1.isBounded⟩
  choose r hr hlt using fun i : ℕ => exists_lt_of_csInf_lt kernel_nonzero
    (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := i)))
  choose has_unit_determinant_submatrix hKs hΦ hsum using hr
  obtain ⟨K, hK, -, cover_sequence_prop, hKV⟩ := diagonalize_cover_sequence F h0 hy constant_family_is_admissible has_unit_determinant_submatrix hKs (fun i b => (hKs i b).2.2.2)
    (fun i => (hΦ i).trans (le_add_of_nonneg_right Nat.one_div_pos_of_nat.le)) fun i => hsum i ▸ (hlt i).le
  exact ⟨K, hK, cover_sequence_prop, fun K' hK' h => hKV.trans (csInf_le hbdd ⟨K', hK', h, rfl⟩)⟩

theorem measure_gap_implies_value_gap : ∃ K : B → Set euclidean_plane, admissible_family_condition (convex_hull_of_map y) K ∧
    product_over_j F T y K = product_over_j F T y (fun _ => convex_hull_of_map y) ∧ ∀ δ > 0, ∃ θ > 0, ∀ K' : B → Set euclidean_plane,
      admissible_family_condition (convex_hull_of_map y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (mean_width (K b) - mean_width (K' b)) →
      product_over_j F T y K + θ ≤ product_over_j F T y K' := by
  have hV := positive_flat_implies_nonempty hy
  obtain ⟨K, hK, hΦ, h_cover_3⟩ := exists_minimal_measure_cover F h0 hy
  refine ⟨K, hK, hΦ.antisymm (optimal_value_antitone_in_cover F h0 hy hK constant_family_is_admissible fun b => (hK b).2.2.2), fun δ hδ => ?_⟩
  by_contra hcon
  push Not at hcon
  choose has_unit_determinant_submatrix hKs hsub h_ih_result_4 hlt using fun i : ℕ => hcon _ (Nat.one_div_pos_of_nat (n := i))
  obtain ⟨K', hK', -, diagonalize_cover_result, hV'⟩ := diagonalize_cover_sequence F h0 hy hK has_unit_determinant_submatrix hKs hsub (fun i => (hlt i).le)
    (m := ∑ b, mean_width (K b) - δ) fun i => by
      have h := h_ih_result_4 i
      rw [sum_sub_distrib] at h
      linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := i)]
  linarith [h_cover_3 K' hK' (diagonalize_cover_result.trans hΦ)]

private theorem convex_combination_partition_bound {K P : B → Set euclidean_plane} (hK : admissible_family_condition (convex_hull_of_map y) K) {c : B → euclidean_plane} (hc : ∀ b, c b ∈ K b)
    {C τ η : ℝ} (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      bounded_entropy_condition F.tovaluation_class_entropy_decomposition_determinant_2 (T.power_2 n) y node (c ∘ node) (n * C) 0) (g_nonzero_tau : 0 ≤ τ) (hτ1 : τ ≤ 1) (hη : 0 < η)
    (hP : ∀ b, Bornology.IsBounded (P b)) (hKP : ∀ b, convex_approximation_information_bounds.convex_combination_toward_point (c b) τ '' K b ⊆ P b) :
    ∃ ψ : entropy_function_axioms (convex_hull_of_map y) B (Flat.eval_subst_valuation y), ψ.derivation_extension_property_derivation_valuation_extension F.tovaluation_class_entropy_decomposition_determinant_2 Subtype.val id ∧
      ψ.val T (mem_convex_hull_of_map y) ≤ (1 - τ) * product_over_j F T y K + τ * C ∧
      ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → convex_hull_of_map y), (∀ a, (pos a : euclidean_plane) ∈ P b) →
        ψ.I b pos ≤ mean_width (P b) + η := by
  classical
  obtain ⟨h_iso_2, h_partition_cover, complex_sign_to_zmod2⟩ := existence_of_optimal_center F h0 hy hK
  choose S hS hSK hV using fun b => diameter_finite_set_approx (hK b).2.1.isBounded (hK b).1 hη
  have hmem : ∀ a : Σ b, S b, (a.2 : euclidean_plane) ∈ K a.1 := fun a => hSK a.1 a.2.2
  let convex_hull_map : (Σ b, S b) → convex_hull_of_map y := fun a => ⟨a.2, (hK a.1).2.2.2 (hmem a)⟩
  let pos₁ : (Σ b, S b) → convex_hull_of_map y := fun a => ⟨convex_approximation_information_bounds.convex_combination_toward_point (c a.1) τ a.2,
    (hK a.1).2.2.2 ((hK a.1).2.2.1 (hmem a) (hc a.1) (sub_nonneg.2 hτ1) g_nonzero_tau (sub_add_cancel 1 τ))⟩
  obtain ⟨ψ, hψ, hle, hI⟩ := exists_partition_with_val_bound F h0 hy Sigma.fst pos₁ (s := (1 - τ) * product_over_j F T y K + τ * C)
    (r := fun b => (1 - τ) * mean_width (K b)) fun n => by
      have h := convex_approximation_information_bounds.convex_combination_preserves_bound (h_partition_cover.bound_implies_inequality F hy (convex_approximation_information_bounds.tensor_power_nonzero_in_good_family h0 n) (mem_convex_hull_of_map y) Sigma.fst convex_hull_map hmem)
        (hC _ Sigma.fst n) g_nonzero_tau hτ1
      rw [h_iso_2.pow, complex_sign_to_zmod2, mul_left_comm, mul_left_comm τ, ← mul_add] at h
      simpa only [Pi.zero_apply, mul_zero, add_zero] using! h
  refine ⟨ψ, hψ, hle, fun b A _ _ pos hp => ?_⟩
  have kernel_nonzero : Nonempty {a : Σ b, S b // a.1 = b} := ⟨⟨⟨b, _, (hS b).choose_spec⟩, rfl⟩⟩
  have hrange : Set.range (Subtype.val ∘ fun a : {a : Σ b, S b // a.1 = b} => pos₁ a) =
      convex_approximation_information_bounds.convex_combination_toward_point (c b) τ '' S b := Set.ext fun p =>
    ⟨fun ⟨⟨⟨_, q⟩, rfl⟩, h⟩ => ⟨q, q.2, h⟩, fun ⟨q, hq, h⟩ => ⟨⟨⟨b, q, hq⟩, rfl⟩, h⟩⟩
  have h_bounded_bound := convex_approximation_information_bounds.information_bounded_set_bound_convex_approximation_information_bounds_2 hy hψ b (hP b) pos hp (fun a : {a : Σ b, S b // a.1 = b} => pos₁ a)
    fun a => hKP b (Set.image_mono (hSK b) (hrange.le ⟨a, rfl⟩))
  rw [hrange, convex_approximation_information_bounds.measure_scaled_convex_combination (S b).finite_toSet.isBounded (hS b) _ hτ1] at h_bounded_bound
  nlinarith [hI b, hV b, mul_nonneg g_nonzero_tau hη.le]

private theorem convex_combination_value_bound {K P : B → Set euclidean_plane} (hK : admissible_family_condition (convex_hull_of_map y) K) {c : B → euclidean_plane} (hc : ∀ b, c b ∈ K b)
    {C τ : ℝ} (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      bounded_entropy_condition F.tovaluation_class_entropy_decomposition_determinant_2 (T.power_2 n) y node (c ∘ node) (n * C) 0) (g_nonzero_tau : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hP : ∀ b, Bornology.IsBounded (P b)) (hKP : ∀ b, convex_approximation_information_bounds.convex_combination_toward_point (c b) τ '' K b ⊆ P b) :
    product_over_j F T y P ≤ (1 - τ) * product_over_j F T y K + τ * C := by
  choose Ψ hΨ complex_sign_to_zmod2 hI using fun i : ℕ =>
    convex_combination_partition_bound F h0 hy hK hc hC g_nonzero_tau hτ1 (Nat.one_div_pos_of_nat (n := i)) hP hKP
  obtain ⟨ψ, hψ, hle⟩ := ultrafilter_limit_exists_indexed_norm_entropy_fiber_3 F (T := T) (K := P) hy (hyperfilter ℕ) Ψ hΨ
    (fun b A _ _ pos hp ε hε => (hyperfilter_reciprocal_tends_to_zero hε).mono fun i hi => by linarith [hI i b A pos hp])
    (mem_convex_hull_of_map y) fun ε hε => Eventually.of_forall fun i => (complex_sign_to_zmod2 i).trans (le_add_of_nonneg_right hε.le)
  exact (infimum_is_lower_bound F hψ).trans hle

theorem exists_finite_convex_hull_approximation {K : B → Set euclidean_plane} (hK : admissible_family_condition (convex_hull_of_map y) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : B → Finset euclidean_plane, (∀ b, (S b).Nonempty ∧ (S b : Set euclidean_plane) ⊆ K b) ∧
      product_over_j F T y (fun b => convexHull ℝ (S b : Set euclidean_plane)) ≤ product_over_j F T y K + ε := by
  choose c hc coefficients_realizable_as_mvpolynomials using fun b => convex_approximation_information_bounds.compact_convex_finite_finset_covering (hK b).1 (hK b).2.1 (hK b).2.2.1
  obtain ⟨C, valuation_compat_3, hC⟩ := convex_approximation_information_bounds.linear_bound_exists F.tovaluation_class_entropy_decomposition_determinant_2 T y c
  have c_plus_eps_pos : 0 < C + ε := by positivity
  have g_nonzero_tau : 0 < ε / (C + ε) := div_pos hε c_plus_eps_pos
  have hτ1 : ε / (C + ε) ≤ 1 := (div_le_one c_plus_eps_pos).2 (le_add_of_nonneg_left valuation_compat_3)
  choose S hS hSK k_subset_s using fun b => coefficients_realizable_as_mvpolynomials b _ g_nonzero_tau hτ1
  refine ⟨S, fun b => ⟨hS b, hSK b⟩, (convex_combination_value_bound F h0 hy hK hc hC g_nonzero_tau.le hτ1
    (fun b => isBounded_convexHull.2 (S b).finite_toSet.isBounded) k_subset_s).trans ?_⟩
  obtain ⟨ψ, -, complex_sign_to_zmod2⟩ := existence_of_optimal_center F h0 hy hK
  have hΦ : 0 ≤ product_over_j F T y K := complex_sign_to_zmod2 ▸ ψ.nonneg_s _ _
  have div_mul_cancel_2 := div_mul_cancel₀ ε c_plus_eps_pos.ne'
  nlinarith [mul_nonneg g_nonzero_tau.le hΦ, mul_pos g_nonzero_tau hε]
end

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
