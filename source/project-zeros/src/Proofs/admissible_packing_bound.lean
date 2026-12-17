module

public import Proofs.tensor_complexity_fisher_info
import Proofs.convex_set_approximation
import Proofs.convex_approximation_information_bounds
import Proofs.tensor_multilinear_bound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

def convex_hull_of_map (y : V → euclidean_plane) : Set euclidean_plane := convexHull ℝ (Set.range y)

def mem_convex_hull_of_map (y : V → euclidean_plane) (v : V) : convex_hull_of_map y := ⟨y v, subset_convexHull ℝ _ ⟨v, rfl⟩⟩

def admissible_family_condition (R : Set euclidean_plane) (K : B → Set euclidean_plane) : Prop :=
  ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b) ∧ K b ⊆ R

def is_admissible_packing (F : Flat) {R : Set euclidean_plane} {G : ℝ} (K : B → Set euclidean_plane) (ψ : entropy_function_axioms R B G) : Prop :=
  ψ.entropy_compatibility F.tovaluation_class_entropy_decomposition_determinant_3 Subtype.val id ∧
    ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), (∀ a, (pos a : euclidean_plane) ∈ K b) →
      ψ.I b pos ≤ mean_width (K b)

def product_over_j (F : Flat) (T : approximation_data_field_sieve_construction B Z W V X) (y : V → euclidean_plane) (K : B → Set euclidean_plane) : ℝ :=
  sInf {r | ∃ ψ : entropy_function_axioms (convex_hull_of_map y) B (Flat.eval_subst_valuation y), is_admissible_packing F K ψ ∧ r = ψ.val T (mem_convex_hull_of_map y)}

variable (F : Flat) {T : approximation_data_field_sieve_construction B Z W V X} {y : V → euclidean_plane}

theorem admissible_via_surjective_node {R : Set euclidean_plane} {G : ℝ} (hG : 0 < G) {ψ : entropy_function_axioms R B G}
    (h : ψ.entropy_compatibility F.tovaluation_class_entropy_decomposition_determinant_3 Subtype.val id)
    {node : A → B} (hn : Function.Surjective node) (pos : A → R)
    (hI : ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ mean_width (node_preimage_positions node (Subtype.val ∘ pos) b)) :
    is_admissible_packing F (fun b => convexHull ℝ (node_preimage_positions node (Subtype.val ∘ pos) b)) ψ := by
  refine ⟨h, ?_⟩
  intro b A' _ _ q hq
  obtain ⟨a₀, ha₀⟩ := hn b
  have : Nonempty {a // node a = b} := ⟨⟨a₀, ha₀⟩⟩
  have hfin : (node_preimage_positions node (Subtype.val ∘ pos) b).Finite := (Set.toFinite _).image _
  have h1 := convex_approximation_information_bounds.information_bounded_set_bound_convex_approximation_information_bounds_3 hG h b (hfin.isCompact_convexHull ℝ).isBounded q hq
    (fun a : {a // node a = b} => pos a) fun a => subset_convexHull ℝ _ ⟨a.1, a.2, rfl⟩
  have e : Set.range (Subtype.val ∘ fun a : {a // node a = b} => pos a) =
      node_preimage_positions node (Subtype.val ∘ pos) b := by
    rw [node_preimage_positions, Set.image_eq_range]; rfl
  rw [e, convex_hull_eq hfin.isBounded] at h1
  rw [convex_hull_eq hfin.isBounded]
  linarith [hI b]

theorem is_admissible_packing.admissible_implies_bound {R : Set euclidean_plane} {G : ℝ} (hG : 0 < G) {K : B → Set euclidean_plane} {ψ : entropy_function_axioms R B G}
    (h : is_admissible_packing F K ψ) (h0 : T ≠ 0) (y : V → R) (node : A → B) (pos : A → R)
    (hp : ∀ a, (pos a : euclidean_plane) ∈ K (node a)) :
    bounded_entropy_condition F.tovaluation_class_entropy_decomposition_determinant_3 T (Subtype.val ∘ y) node (Subtype.val ∘ pos) (ψ.val T y)
      fun b => mean_width (K b) := by
  intro M _ graded_module_and_diophantine_approximation u θ kernel_nonzero_2
  have e := h.1 ((T.weighted_sum_constrain node graded_module_and_diophantine_approximation).loc_product_form_transfer u θ) (Sum.elim y pos)
  rw [Function.id_comp, Sum.comp_elim] at e
  rw [← e]
  refine (ψ.dist_cubic_root_bound _ _ u θ).trans ?_
  rw [ψ.complexity_additive_formula hG h0 y node pos graded_module_and_diophantine_approximation fun b => convex_approximation_information_bounds.nonzero_sum_implies_nonempty_fiber kernel_nonzero_2 b]
  gcongr with b
  exact h.2 b _ _ fun a => by obtain ⟨a, rfl⟩ := a; exact hp a

private theorem is_admissible_packing.mono {R : Set euclidean_plane} {G : ℝ} (hG : 0 < G) {K K' : B → Set euclidean_plane} {ψ : entropy_function_axioms R B G}
    (h : is_admissible_packing F K ψ) (hK : admissible_family_condition R K) (hK' : admissible_family_condition R K') (k_subset_k' : ∀ b, K b ⊆ K' b) :
    is_admissible_packing F K' ψ := by
  refine ⟨h.1, ?_⟩
  intro b A _ _ pos hp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨S, nonempty_set, hSK, hS⟩ := diameter_finite_approximation (hK b).2.1.isBounded (hK b).1 hε
  have : Nonempty S := nonempty_set.to_subtype
  let q : S → R := fun s => ⟨s, (hK b).2.2.2 (hSK s.2)⟩
  have h1 := convex_approximation_information_bounds.information_bounded_set_bound_convex_approximation_information_bounds_3 hG h.1 b (hK' b).2.1.isBounded pos hp q
    fun s => k_subset_k' b (hSK s.2)
  have h2 := h.2 b S q fun s => hSK s.2
  have e : Set.range (Subtype.val ∘ q) = (S : Set euclidean_plane) := by ext p; simp [q]
  rw [e] at h1
  linarith

private theorem ultrafilter_limit_admissible {R : Set euclidean_plane} {G : ℝ} (hG : 0 < G) (𝒰 : Ultrafilter ℕ)
    (Ψ : ℕ → entropy_function_axioms R B G) (hΨ : ∀ i, (Ψ i).entropy_compatibility F.tovaluation_class_entropy_decomposition_determinant_3 Subtype.val id) {K : B → Set euclidean_plane}
    (hI : ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R),
      (∀ a, (pos a : euclidean_plane) ∈ K b) → ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).I b pos ≤ mean_width (K b) + ε)
    (y : V → R) {s : ℝ} (hs : ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).val T y ≤ s + ε) :
    ∃ ψ : entropy_function_axioms R B G, is_admissible_packing F K ψ ∧ ψ.val T y ≤ s := by
  obtain ⟨ψ, hlim⟩ := entropy_function_axioms.phi_limit_full hG 𝒰 Ψ
  refine ⟨ψ, ⟨?_, ?_⟩, le_of_forall_pos_le_add fun ε hε => le_of_tendsto (hlim T y) (hs ε hε)⟩
  · intro V' X' _ _ _ T' y'
    exact tendsto_nhds_unique (hlim _ _) ((tendsto_congr fun i => hΨ i T' y').2 tendsto_const_nhds)
  · intro b A _ _ pos hp
    exact le_of_forall_pos_le_add fun ε hε =>
      le_of_tendsto ((hlim _ pos).div_const _) (hI b A pos hp ε hε)

private theorem hyperfilter_inverse_tends_to_zero {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in (hyperfilter ℕ : Filter ℕ), 1 / ((i : ℝ) + 1) ≤ ε :=
  Nat.hyperfilter_le_atTop
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (eventually_le_nhds hε))

theorem infimum_is_lower_bound {K : B → Set euclidean_plane} {ψ : entropy_function_axioms (convex_hull_of_map y) B (Flat.eval_subst_valuation y)} (h : is_admissible_packing F K ψ) :
    product_over_j F T y K ≤ ψ.val T (mem_convex_hull_of_map y) :=
  csInf_le ⟨0, by rintro _ ⟨ψ', -, rfl⟩; exact ψ'.s_nonneg _ _⟩ ⟨ψ, h, rfl⟩

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
private theorem constant_family_is_valid [Nonempty V] : admissible_family_condition (convex_hull_of_map y) fun _ : B => convex_hull_of_map y :=
  fun _ => ⟨(Set.range_nonempty y).mono (subset_convexHull ℝ _),
    (Set.finite_range y).isCompact_convexHull ℝ, convex_convexHull ℝ _, subset_rfl⟩

omit [DecidableEq V] in
private theorem positive_measure_implies_nonempty (hy : 0 < Flat.eval_subst_valuation y) : Nonempty V := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Subsingleton.elim y fun _ => 0, constant_zero_indexed_norm_entropy_fiber] at hy
    exact absurd hy (lt_irrefl 0)
  · exact hV

omit [DecidableEq V] in
private theorem g_bounded_by_measure (pos : A → convex_hull_of_map y) : F.g (Subtype.val ∘ pos) ≤ Flat.eval_subst_valuation y := by
  rw [convex_approximation_information_bounds.flat_measure_range, eq_range, ← convex_hull_eq (Set.finite_range y).isBounded]
  exact mono_indexed_norm_entropy_fiber_3 (Set.range_subset_iff.2 fun a => (pos a).2)
    ((Set.finite_range y).isCompact_convexHull ℝ).isBounded

section
variable (h0 : T ≠ 0) (hy : 0 < Flat.eval_subst_valuation y)
include h0 hy

private theorem exists_packing_from_approximations (node : A → B) (pos : A → convex_hull_of_map y) {s : ℝ} {r : B → ℝ}
    (h : ∀ n : ℕ, bounded_entropy_condition F.tovaluation_class_entropy_decomposition_determinant_3 (T.power_2 n) y node (Subtype.val ∘ pos) (n * s) r) :
    ∃ ψ : entropy_function_axioms (convex_hull_of_map y) B (Flat.eval_subst_valuation y), ψ.entropy_compatibility F.tovaluation_class_entropy_decomposition_determinant_3 Subtype.val id ∧
      ψ.val T (mem_convex_hull_of_map y) ≤ s ∧ ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b := by
  have := positive_measure_implies_nonempty hy
  exact existence_of_bounding_functional F.tovaluation_class_entropy_decomposition_determinant_3 Subtype.val hy (by intro V' _ _ p; exact g_bounded_by_measure F p) h0
    (mem_convex_hull_of_map y) node pos s r h

private theorem exists_admissible_packing {K : B → Set euclidean_plane} (hK : admissible_family_condition (convex_hull_of_map y) K) :
    ∃ ψ : entropy_function_axioms (convex_hull_of_map y) B (Flat.eval_subst_valuation y), is_admissible_packing F K ψ := by
  choose c hc using fun b => (hK b).1
  let p : B → convex_hull_of_map y := fun b => ⟨c b, (hK b).2.2.2 (hc b)⟩
  obtain ⟨C, -, hC⟩ := convex_approximation_information_bounds.exists_linear_bound F.tovaluation_class_entropy_decomposition_determinant_3 T y c
  obtain ⟨ψ, hψ, -, hI⟩ := exists_packing_from_approximations F h0 hy id p (s := C) (r := 0) fun n => hC B id n
  refine ⟨ψ, hψ, ?_⟩
  intro b A _ _ pos hq
  have : Nonempty {a // id a = b} := ⟨⟨b, rfl⟩⟩
  have h3 := hI b
  simp only [Pi.zero_apply] at h3
  linarith [convex_approximation_information_bounds.information_bounded_set_bound_convex_approximation_information_bounds_3 hy hψ b (hK b).2.1.isBounded pos hq
    (fun a : {a // id a = b} => p a) fun a => by obtain ⟨a, rfl⟩ := a; exact hc a,
    nonneg_indexed_norm_entropy_fiber_3 (Set.finite_range (Subtype.val ∘ fun a : {a // id a = b} => p a)).isBounded]

theorem chain_has_minimum {K : B → Set euclidean_plane} (hK : admissible_family_condition (convex_hull_of_map y) K) :
    ∃ ψ : entropy_function_axioms (convex_hull_of_map y) B (Flat.eval_subst_valuation y), is_admissible_packing F K ψ ∧ ψ.val T (mem_convex_hull_of_map y) = product_over_j F T y K := by
  obtain ⟨h_iso_2, h_partition_cover⟩ := exists_admissible_packing F h0 hy hK
  choose t ht hlt using fun i : ℕ => exists_lt_of_csInf_lt
    (s := {r | ∃ ψ : entropy_function_axioms (convex_hull_of_map y) B (Flat.eval_subst_valuation y), is_admissible_packing F K ψ ∧ r = ψ.val T (mem_convex_hull_of_map y)})
    ⟨_, h_iso_2, h_partition_cover, rfl⟩
    (lt_add_of_pos_right (product_over_j F T y K) (Nat.one_div_pos_of_nat (n := i)))
  simp only [Set.mem_setOf_eq] at ht
  choose Ψ hA he using ht
  obtain ⟨ψ, hψ, hle⟩ := ultrafilter_limit_admissible F hy (hyperfilter ℕ) Ψ (fun i => (hA i).1) (K := K)
    (by
      intro b A _ _ pos hp ε hε
      exact .of_forall fun i => ((hA i).2 b A pos hp).trans (le_add_of_nonneg_right hε.le))
    (mem_convex_hull_of_map y) (s := product_over_j F T y K) fun ε hε =>
      (hyperfilter_inverse_tends_to_zero hε).mono fun i hi => by linarith [hlt i, he i]
  exact ⟨ψ, hψ, le_antisymm hle (infimum_is_lower_bound F hψ)⟩

theorem optimum_anti_monotone {K K' : B → Set euclidean_plane} (hK : admissible_family_condition (convex_hull_of_map y) K) (hK' : admissible_family_condition (convex_hull_of_map y) K')
    (h : ∀ b, K b ⊆ K' b) : product_over_j F T y K' ≤ product_over_j F T y K := by
  obtain ⟨ψ, hψ, e⟩ := chain_has_minimum F h0 hy hK
  exact (infimum_is_lower_bound F (hψ.mono F hy hK hK' h)).trans_eq e

theorem approximate_lower_bound {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧
    (T.power_2 ν).loc_product_form_transfer u θ ≠ 0 ∧
    ν * (product_over_j F T y (fun _ => convex_hull_of_map y) - ε) ≤ F.val (mk_problem_instance ((T.power_2 ν).loc_product_form_transfer u θ) y) := by
  have := positive_measure_implies_nonempty hy
  by_contra kernel_nonzero_2
  push_neg at kernel_nonzero_2
  have h_node_preimage : ∀ b, node_preimage_positions Prod.fst (Subtype.val ∘ fun p : B × V => mem_convex_hull_of_map y p.2) b =
      Set.range y := by
    intro b; ext q; simp [node_preimage_positions, mem_convex_hull_of_map]
  obtain ⟨ψ, hψ, complex_sign_to_zmod2, hI⟩ := exists_packing_from_approximations F h0 hy Prod.fst (fun p : B × V => mem_convex_hull_of_map y p.2)
    (r := fun _ => Flat.eval_subst_valuation y) fun n => convex_approximation_information_bounds.bound_via_g_and_val F.tovaluation_class_entropy_decomposition_determinant_3 y _ _
      (by
        rw [convex_approximation_information_bounds.flat_measure_range, eq_range]
        refine mono_indexed_norm_entropy_fiber_3 ?_ (Set.finite_range y).isBounded
        rintro _ ⟨v | p, rfl⟩
        exacts [⟨v, rfl⟩, ⟨p.2, rfl⟩])
      (convex_approximation_information_bounds.scaled_bound_trivial F.tovaluation_class_entropy_decomposition_determinant_3 y (fun ν hν u θ hθ hc => (kernel_nonzero_2 ν hν u θ hθ hc).le) n)
  have hadm := admissible_via_surjective_node F hy hψ Prod.fst_surjective (fun p : B × V => mem_convex_hull_of_map y p.2)
    fun b => (hI b).trans_eq (by rw [h_node_preimage, eq_range])
  simp only [h_node_preimage] at hadm
  linarith [(infimum_is_lower_bound F hadm : product_over_j F T y (fun _ => convex_hull_of_map y) ≤ _)]

private theorem intersection_preserves_bounds {L : B → Set euclidean_plane} (hL : admissible_family_condition (convex_hull_of_map y) L)
    (has_unit_determinant_submatrix : ℕ → B → Set euclidean_plane) (hKs : ∀ i, admissible_family_condition (convex_hull_of_map y) (has_unit_determinant_submatrix i)) (hsub : ∀ i b, has_unit_determinant_submatrix i b ⊆ L b)
    {s m : ℝ} (hs : ∀ i : ℕ, product_over_j F T y (has_unit_determinant_submatrix i) ≤ s + 1 / ((i : ℝ) + 1))
    (hm : ∀ i : ℕ, ∑ b, mean_width (has_unit_determinant_submatrix i b) ≤ m + 1 / ((i : ℝ) + 1)) :
    ∃ K, admissible_family_condition (convex_hull_of_map y) K ∧ (∀ b, K b ⊆ L b) ∧ product_over_j F T y K ≤ s ∧ ∑ b, mean_width (K b) ≤ m := by
  choose K hK box_extension_bound using fun b => convex_approximation_information_bounds.ultrafilter_limit_convex_set (hyperfilter ℕ) (hL b).2.1
    (fun i => has_unit_determinant_submatrix i b) fun i => (hKs i b).imp_right (And.imp_right (And.imp_right fun _ => hsub i b))
  have cubic_diophantine_bound_for_helper_fn := fun δ (hδ : (0 : ℝ) < δ) => Filter.eventually_all.2 fun b => box_extension_bound b δ hδ
  choose integral_lift hψs h_psi_eq using fun i => chain_has_minimum F h0 hy (hKs i)
  obtain ⟨ψ, hψ, hle⟩ := ultrafilter_limit_admissible F hy (hyperfilter ℕ) integral_lift (fun i => (hψs i).1) (K := K)
    (by
      intro b A _ _ pos hp ε hε
      obtain ⟨δ, h_delta_nonneg_3, h_delta_bound_4⟩ := exists_pos_mul_lt hε (Real.pi + Fintype.card A)
      filter_upwards [cubic_diophantine_bound_for_helper_fn δ h_delta_nonneg_3] with i hi
      choose q hq h_q_in_omega_set using fun a => (hi b).1 _ (hp a)
      let q' : A → convex_hull_of_map y := fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩
      have h1 := convex_approximation_information_bounds.information_perturbation_bound hy (hψs i).1 b pos q' h_q_in_omega_set
      have h2 := (hψs i).2 b A q' hq
      linarith [diameter_approx_bound_indexed_norm_entropy_fiber_3 (hK b).2.1.isBounded h_delta_nonneg_3.le (hi b).2])
    (mem_convex_hull_of_map y) (s := s) fun ε hε => (hyperfilter_inverse_tends_to_zero hε).mono fun i hi => by
      rw [h_psi_eq i]; linarith [hs i]
  refine ⟨K, fun b => (hK b).imp_right (And.imp_right (And.imp_right (·.trans (hL b).2.2.2))),
    fun b => (hK b).2.2.2, (infimum_is_lower_bound F hψ).trans hle, le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨δ, h_delta_nonneg_3, e⟩ := exists_pos_mul_lt hε (1 + Fintype.card B * Real.pi)
  obtain ⟨i, hi, hn⟩ := ((hyperfilter_inverse_tends_to_zero h_delta_nonneg_3).and (cubic_diophantine_bound_for_helper_fn δ h_delta_nonneg_3)).exists
  have := sum_le_sum fun b (_ : b ∈ univ) =>
    diameter_approx_bound_indexed_norm_entropy_fiber_3 (hKs i b).2.1.isBounded h_delta_nonneg_3.le (hn b).1
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at this
  linarith [hm i]

private theorem exists_minimal_cost_cover : ∃ K : B → Set euclidean_plane, admissible_family_condition (convex_hull_of_map y) K ∧
    product_over_j F T y K ≤ product_over_j F T y (fun _ => convex_hull_of_map y) ∧ ∀ K' : B → Set euclidean_plane, admissible_family_condition (convex_hull_of_map y) K' →
      product_over_j F T y K' ≤ product_over_j F T y (fun _ => convex_hull_of_map y) → ∑ b, mean_width (K b) ≤ ∑ b, mean_width (K' b) := by
  have := positive_measure_implies_nonempty hy
  let S := {t | ∃ K' : B → Set euclidean_plane, admissible_family_condition (convex_hull_of_map y) K' ∧
    product_over_j F T y K' ≤ product_over_j F T y (fun _ => convex_hull_of_map y) ∧ t = ∑ b, mean_width (K' b)}
  have hbdd : BddBelow S := ⟨0, by
    rintro _ ⟨K', hK', -, rfl⟩
    exact sum_nonneg fun b _ => nonneg_indexed_norm_entropy_fiber_3 (hK' b).2.1.isBounded⟩
  choose t ht hlt using fun i : ℕ => exists_lt_of_csInf_lt (s := S)
    ⟨_, _, constant_family_is_valid, le_rfl, rfl⟩ (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := i)))
  choose has_unit_determinant_submatrix hKs hΦ he using ht
  obtain ⟨K, hK, -, cover_sequence_prop, term_llixxv⟩ := intersection_preserves_bounds F h0 hy constant_family_is_valid has_unit_determinant_submatrix hKs
    (fun i b => (hKs i b).2.2.2)
    (fun i => (hΦ i).trans (le_add_of_nonneg_right Nat.one_div_pos_of_nat.le))
    fun i => (he i).ge.trans (hlt i).le
  exact ⟨K, hK, cover_sequence_prop, fun K' hK' diagonalize_cover_result => term_llixxv.trans (csInf_le hbdd ⟨K', hK', diagonalize_cover_result, rfl⟩)⟩

theorem exists_strictly_optimal_cover : ∃ K : B → Set euclidean_plane, admissible_family_condition (convex_hull_of_map y) K ∧
    product_over_j F T y K = product_over_j F T y (fun _ => convex_hull_of_map y) ∧ ∀ δ > 0, ∃ θ > 0, ∀ K' : B → Set euclidean_plane,
      admissible_family_condition (convex_hull_of_map y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (mean_width (K b) - mean_width (K' b)) →
      product_over_j F T y K + θ ≤ product_over_j F T y K' := by
  have := positive_measure_implies_nonempty hy
  obtain ⟨K, hK, cover_sequence_prop, h_cover_2⟩ := exists_minimal_cost_cover F h0 hy
  refine ⟨K, hK, le_antisymm cover_sequence_prop (optimum_anti_monotone F h0 hy hK constant_family_is_valid fun b => (hK b).2.2.2),
    fun δ hδ => ?_⟩
  by_contra hno
  push_neg at hno
  choose has_unit_determinant_submatrix hKs hsub h_comp_witness hΦs using fun i : ℕ => hno _ (Nat.one_div_pos_of_nat (n := i))
  obtain ⟨K'', h_alg_map_eq, -, h_eval_sum_endo, h_m_lt_z⟩ := intersection_preserves_bounds F h0 hy hK has_unit_determinant_submatrix hKs hsub
    (m := ∑ b, mean_width (K b) - δ) (fun i => (hΦs i).le) fun i => by
      have := h_comp_witness i
      rw [sum_sub_distrib] at this
      linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := i)]
  linarith [h_cover_2 K'' h_alg_map_eq (h_eval_sum_endo.trans cover_sequence_prop)]

private theorem exists_approximate_partition {K P : B → Set euclidean_plane} (hK : admissible_family_condition (convex_hull_of_map y) K) {c : B → euclidean_plane}
    (hc : ∀ b, c b ∈ K b) {C τ η : ℝ}
    (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      bounded_entropy_condition F.tovaluation_class_entropy_decomposition_determinant_3 (T.power_2 n) y node (c ∘ node) (n * C) 0) (g_nonzero_tau : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hη : 0 < η) (hP : ∀ b, Bornology.IsBounded (P b))
    (hKP : ∀ b, convex_approximation_information_bounds.convex_combination_toward_point (c b) τ '' K b ⊆ P b) :
    ∃ ψ : entropy_function_axioms (convex_hull_of_map y) B (Flat.eval_subst_valuation y), ψ.entropy_compatibility F.tovaluation_class_entropy_decomposition_determinant_3 Subtype.val id ∧
      ψ.val T (mem_convex_hull_of_map y) ≤ (1 - τ) * product_over_j F T y K + τ * C ∧
      ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → convex_hull_of_map y),
        (∀ a, (pos a : euclidean_plane) ∈ P b) → ψ.I b pos ≤ mean_width (P b) + η := by
  classical
  obtain ⟨h_iso_2, h_partition_cover, e₀⟩ := chain_has_minimum F h0 hy hK
  choose S nonempty_set hSK h_surj_9 using fun b => diameter_finite_approximation (hK b).2.1.isBounded (hK b).1 hη
  have hm : ∀ a : Σ b, S b, (a.2 : euclidean_plane) ∈ K a.1 := fun a => hSK a.1 a.2.2
  have hr : ∀ b, K b ⊆ convex_hull_of_map y := fun b => (hK b).2.2.2
  let p : (Σ b, S b) → convex_hull_of_map y := fun a => ⟨convex_approximation_information_bounds.convex_combination_toward_point (c a.1) τ a.2,
    convex_convexHull ℝ _ (hr _ (hm a)) (hr _ (hc a.1)) (by linarith) g_nonzero_tau (by ring)⟩
  obtain ⟨ψ, hψ, complex_sign_to_zmod2, hI⟩ := exists_packing_from_approximations F h0 hy Sigma.fst p
    (s := (1 - τ) * product_over_j F T y K + τ * C) (r := fun b => (1 - τ) * mean_width (K b)) fun n => by
      intro M _ graded_module_and_diophantine_approximation u θ kernel_nonzero_2
      have h3 := convex_approximation_information_bounds.bound_convex_combination (h_partition_cover.admissible_implies_bound F hy (convex_approximation_information_bounds.tensor_power_nonzero h0 n)
        (mem_convex_hull_of_map y) Sigma.fst (fun a => ⟨a.2, hr _ (hm a)⟩) hm) (hC _ Sigma.fst n) g_nonzero_tau hτ1
        M graded_module_and_diophantine_approximation u θ kernel_nonzero_2
      simp only [h_iso_2.pow, e₀, Pi.zero_apply, mul_zero, add_zero] at h3
      exact h3.trans_eq (by ring)
  refine ⟨ψ, hψ, complex_sign_to_zmod2, ?_⟩
  intro b A _ _ q hq
  obtain ⟨s₀, hs₀⟩ := nonempty_set b
  have : Nonempty {a : Σ b, S b // a.1 = b} := ⟨⟨⟨b, s₀, hs₀⟩, rfl⟩⟩
  have h1 := convex_approximation_information_bounds.information_bounded_set_bound_convex_approximation_information_bounds_3 hy hψ b (hP b) q hq
    (fun a : {a : Σ b, S b // a.1 = b} => p a) fun a => by
      obtain ⟨⟨b', s, hs⟩, rfl⟩ := a
      exact hKP b' ⟨s, hSK b' hs, rfl⟩
  have h3 := mono_indexed_norm_entropy_fiber_3 (K := convex_approximation_information_bounds.convex_combination_toward_point (c b) τ '' (S b : Set euclidean_plane)) (by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨⟨⟨b, s, hs⟩, rfl⟩, rfl⟩)
    (Set.finite_range (Subtype.val ∘ fun a : {a : Σ b, S b // a.1 = b} => p a)).isBounded
  rw [convex_approximation_information_bounds.measure_scaling_convex_combination (S b).finite_toSet.isBounded (Finset.coe_nonempty.2 (nonempty_set b)) _ hτ1]
    at h3
  nlinarith [mul_le_mul_of_nonneg_left (h_surj_9 b) (sub_nonneg.2 hτ1), hI b, mul_nonneg g_nonzero_tau hη.le]

private theorem cost_bound_via_convex_combination {K P : B → Set euclidean_plane} (hK : admissible_family_condition (convex_hull_of_map y) K) {c : B → euclidean_plane}
    (hc : ∀ b, c b ∈ K b) {C τ : ℝ}
    (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      bounded_entropy_condition F.tovaluation_class_entropy_decomposition_determinant_3 (T.power_2 n) y node (c ∘ node) (n * C) 0) (g_nonzero_tau : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hP : ∀ b, Bornology.IsBounded (P b)) (hKP : ∀ b, convex_approximation_information_bounds.convex_combination_toward_point (c b) τ '' K b ⊆ P b) :
    product_over_j F T y P ≤ (1 - τ) * product_over_j F T y K + τ * C := by
  choose Ψ hΨ complex_sign_to_zmod2 hI using fun i : ℕ => exists_approximate_partition F h0 hy hK hc hC g_nonzero_tau hτ1
    (η := 1 / ((i : ℝ) + 1)) Nat.one_div_pos_of_nat hP hKP
  obtain ⟨ψ, hψ, hle⟩ := ultrafilter_limit_admissible F hy (hyperfilter ℕ) Ψ hΨ (K := P)
    (by
      intro b A _ _ pos hp ε hε
      exact (hyperfilter_inverse_tends_to_zero hε).mono fun i hi => (hI i b A pos hp).trans (by linarith))
    (mem_convex_hull_of_map y) fun ε hε => .of_forall fun i => (complex_sign_to_zmod2 i).trans (le_add_of_nonneg_right hε.le)
  exact (infimum_is_lower_bound F hψ).trans hle

theorem exists_finite_finset_approximation {K : B → Set euclidean_plane} (hK : admissible_family_condition (convex_hull_of_map y) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : B → Finset euclidean_plane, (∀ b, (S b).Nonempty ∧ (S b : Set euclidean_plane) ⊆ K b) ∧
      product_over_j F T y (fun b => convexHull ℝ (S b : Set euclidean_plane)) ≤ product_over_j F T y K + ε := by
  choose c hc coefficients_realizable_as_mvpolynomials using fun b =>
    convex_approximation_information_bounds.compact_convex_finite_hull_cover (hK b).1 (hK b).2.1 (hK b).2.2.1
  obtain ⟨C, valuation_compat_3, hC⟩ := convex_approximation_information_bounds.exists_linear_bound F.tovaluation_class_entropy_decomposition_determinant_3 T y c
  have c_plus_eps_pos : 0 < C + ε := by linarith
  have g_nonzero_tau : 0 < ε / (C + ε) := div_pos hε c_plus_eps_pos
  have hτ1 : ε / (C + ε) ≤ 1 := (div_le_one c_plus_eps_pos).2 (by linarith)
  choose S nonempty_set hSK hsub using fun b => coefficients_realizable_as_mvpolynomials b _ g_nonzero_tau hτ1
  refine ⟨S, fun b => ⟨nonempty_set b, hSK b⟩, ?_⟩
  have h1 := cost_bound_via_convex_combination F h0 hy hK hc hC g_nonzero_tau.le hτ1
    (P := fun b => convexHull ℝ (S b : Set euclidean_plane))
    (fun b => ((S b).finite_toSet.isCompact_convexHull ℝ).isBounded) hsub
  obtain ⟨ψ, -, e⟩ := chain_has_minimum F h0 hy hK
  have phi_zero : 0 ≤ product_over_j F T y K := e ▸ ψ.s_nonneg _ _
  have div_mul_cancel_3 : ε / (C + ε) * C ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ c_plus_eps_pos]; nlinarith
  nlinarith [mul_nonneg g_nonzero_tau.le phi_zero]
end

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
