import Proofs.valuation_approximation_graph_2

noncomputable section
namespace bounded_height_framework.valuation_derivation_framework
open bounded_height_framework.derivation_valuation_complex Classical
namespace valuation_approximation_graph

section valuation_subring_classification_extended_scheme_height_properti
variable {p : ℕ} [Fact p.Prime]
local notation "K" => PadicAlgCl p

theorem triangular_map (x y z : K) : ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖ := by
  have h := IsUltrametricDist.norm_add_le_max (x - y) (y - z)
  rwa [sub_add_sub_cancel] at h

theorem norm_le_max_norm_sub (x y : K) : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by simpa using triangular_map x y 0

def pick_element (S : Set K) : K := if 0 ∈ S then 0 else Classical.epsilon (· ∈ S)
def open_ball (b r : K) : Set K := {x | ‖x - b‖ < ‖r‖}
def tuple_x (b r : K) : Set K := {x | ‖x - b‖ ≤ ‖r‖}
def matrix_selector (Z : Set K) (r b : K) : K := if (Z ∩ open_ball b r).Nonempty then pick_element (Z ∩ open_ball b r) else pick_element (open_ball b r)

theorem min_elem_mem {S : Set K} (h : S.Nonempty) : pick_element S ∈ S := by
  unfold pick_element
  split_ifs with h0
  · exact h0
  · exact Classical.epsilon_spec h

theorem min_elem_zero {S : Set K} (h : 0 ∈ S) : pick_element S = 0 := if_pos h

theorem open_ball_eq_of_close_centers {b b' r : K} (h : ‖b - b'‖ < ‖r‖) : open_ball b r = open_ball b' r := by
  ext x
  exact ⟨fun hx => (triangular_map x b b').trans_lt (max_lt hx h),
    fun hx => (triangular_map x b' b).trans_lt (max_lt hx (by rwa [norm_sub_rev]))⟩

theorem closed_ball_eq_of_close_centers {b b' r : K} (h : ‖b - b'‖ ≤ ‖r‖) : tuple_x b r = tuple_x b' r := by
  ext x
  exact ⟨fun hx => (triangular_map x b b').trans (max_le hx h),
    fun hx => (triangular_map x b' b).trans (max_le hx (by rwa [norm_sub_rev]))⟩

theorem center_in_open_ball {b r : K} (h : r ≠ 0) : b ∈ open_ball b r := by simp [open_ball, h]

theorem center_in_closed_ball (b r : K) : b ∈ tuple_x b r := by simp [tuple_x]

theorem reduce_in_open_ball (Z : Set K) {r : K} (h : r ≠ 0) (b : K) : matrix_selector Z r b ∈ open_ball b r := by
  unfold matrix_selector
  split_ifs with h0
  · exact (min_elem_mem h0).2
  · exact min_elem_mem ⟨b, center_in_open_ball h⟩

theorem norm_lt_one_of_condition {c a : K} (h : stabilized_up_to_n c a ∨ a = 0) : ‖a‖ < 1 := h.elim (·.1) fun h => by simp [h]

theorem move {c a b r : K} (h : ‖c‖ < max ‖a‖ ‖r‖) (hb : ‖a - b‖ ≤ ‖r‖) : ‖c‖ < max ‖b‖ ‖r‖ :=
  h.trans_le (max_le ((norm_le_max_norm_sub a b).trans (max_le (hb.trans (le_max_right _ _)) (le_max_left _ _))) (le_max_right _ _))

theorem predicate_from_ball_membership {c a r b x : K} (h : good_sequence_properties c a r) (hb : ‖b - a‖ ≤ ‖r‖) (h0 : 0 ∉ open_ball b r) (hx : x ∈ open_ball b r) :
    stabilized_up_to_n c x := by
  have hxa : ‖x - a‖ ≤ ‖r‖ := (triangular_map x b a).trans (max_le (le_of_lt hx) hb)
  have hr : ‖r‖ ≤ ‖x‖ := by
    by_contra hlt
    apply h0
    rw [← open_ball_eq_of_close_centers hx]
    simpa [open_ball] using hlt
  refine ⟨(norm_le_max_norm_sub x a).trans_lt (max_lt (hxa.trans_lt h.2.2.1) (norm_lt_one_of_condition h.1)), Or.inr ?_⟩
  have := move h.2.2.2 (b := x) (by rwa [norm_sub_rev])
  rwa [max_eq_left hr] at this

structure data_structure_valuation_approximation_graph (c : K) where
  Z : Set K
  G : Finset K
  fin : Z.Finite
  zero : 0 ∈ Z
  ok : ∀ z ∈ Z, stabilized_up_to_n c z ∨ z = 0
  max_distance : ∀ g ∈ G, g ≠ 0 ∧ ‖g‖ < 1
  inj : ∀ g ∈ G, ∀ g' ∈ G, ‖g‖ = ‖g'‖ → g = g'
  sigma_tendsto_at_top : ∃ g ∈ G, ‖c‖ < ‖g‖
  dist : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → ∃ g ∈ G, ‖g‖ = ‖z - z'‖

variable {c : PadicAlgCl p} (Q : data_structure_valuation_approximation_graph c)
def data_structure_valuation_approximation_graph.V : Type := {q : K × K // q.1 ∈ Q.Z ∧ q.2 ∈ Q.G ∧ good_sequence_properties c q.1 q.2 ∧ pick_element (Q.Z ∩ tuple_x q.1 q.2) = q.1}
def data_structure_valuation_approximation_graph.no_element_between (r r' : K) : Prop := ‖r‖ < ‖r'‖ ∧ ∀ g ∈ Q.G, ¬ (‖r‖ < ‖g‖ ∧ ‖g‖ < ‖r'‖)

theorem data_structure_valuation_approximation_graph.finite_2 : Finite Q.V :=
  ((Q.fin.prod Q.G.finite_toSet).subset fun _ h => ⟨h.1, h.2.1⟩ :
    {q : K × K | q.1 ∈ Q.Z ∧ q.2 ∈ Q.G ∧ good_sequence_properties c q.1 q.2 ∧ pick_element (Q.Z ∩ tuple_x q.1 q.2) = q.1}.Finite).to_subtype

theorem data_structure_valuation_approximation_graph.exists_V_near {z r : K} (hz : z ∈ Q.Z) (hr : r ∈ Q.G) (h : ‖c‖ < max ‖z‖ ‖r‖) :
    ∃ x : Q.V, x.1.2 = r ∧ ‖z - x.1.1‖ ≤ ‖r‖ := by
  have hm := min_elem_mem (S := Q.Z ∩ tuple_x z r) ⟨z, hz, center_in_closed_ball z r⟩
  have hn : ‖z - pick_element (Q.Z ∩ tuple_x z r)‖ ≤ ‖r‖ := by rw [norm_sub_rev]; exact hm.2
  exact ⟨⟨(pick_element (Q.Z ∩ tuple_x z r), r), hm.1, hr, ⟨Q.ok _ hm.1, (Q.max_distance r hr).1, (Q.max_distance r hr).2, move h hn⟩,
    by rw [← closed_ball_eq_of_close_centers hn]⟩, rfl, hn⟩

theorem data_structure_valuation_approximation_graph.V_small_component_zero (x : Q.V) (h : ‖x.1.1‖ ≤ ‖x.1.2‖) : x.1.1 = 0 :=
  x.2.2.2.2.symm.trans (min_elem_zero ⟨Q.zero, by simpa [tuple_x] using h⟩)

theorem data_structure_valuation_approximation_graph.mk_word {a r r' : K} (ha : a ∈ Q.Z) (h : Q.no_element_between r r') : Q.Z ∩ open_ball a r' = Q.Z ∩ tuple_x a r := by
  ext z
  refine and_congr_right fun hz => ⟨fun h1 => ?_, fun h1 => lt_of_le_of_lt h1 h.1⟩
  by_contra h2
  have h3 : ‖r‖ < ‖z - a‖ := not_le.1 h2
  obtain ⟨g, hg, e⟩ := Q.dist z hz a ha (by rintro rfl; simp at h3; exact absurd h3 (not_lt.2 (norm_nonneg _)))
  exact h.2 g hg ⟨e ▸ h3, e ▸ h1⟩

theorem data_structure_valuation_approximation_graph.projection_fixes_element (x : Q.V) {r' : K} (h : Q.no_element_between x.1.2 r') : matrix_selector Q.Z r' x.1.1 = x.1.1 := by
  unfold matrix_selector
  rw [Q.mk_word x.2.1 h, if_pos ⟨_, x.2.1, center_in_closed_ball _ _⟩, x.2.2.2.2]

theorem data_structure_valuation_approximation_graph.projection_norm_bound_and_trichotomy (x : Q.V) (b : K) (hb : ‖b - x.1.1‖ ≤ ‖x.1.2‖) :
    ‖matrix_selector Q.Z x.1.2 b - b‖ < ‖x.1.2‖ ∧ (stabilized_up_to_n c (matrix_selector Q.Z x.1.2 b) ∨ matrix_selector Q.Z x.1.2 b = 0) := by
  have hm := reduce_in_open_ball Q.Z x.2.2.2.1.2.1 b
  refine ⟨hm, ?_⟩
  by_cases h0 : (Q.Z ∩ open_ball b x.1.2).Nonempty
  · rw [matrix_selector, if_pos h0]; exact Q.ok _ (min_elem_mem h0).1
  · exact Or.inl (predicate_from_ball_membership x.2.2.2.1 hb (fun h => h0 ⟨0, Q.zero, h⟩) hm)

theorem data_structure_valuation_approximation_graph.gen_set_at_j (t : K) (h : ∃ g ∈ Q.G, ‖t‖ < ‖g‖) : ∃ g ∈ Q.G, Q.no_element_between t g := by
  obtain ⟨g, hg, hm⟩ := (Q.G.filter fun g => ‖t‖ < ‖g‖).exists_min_image (‖·‖)
    (by obtain ⟨g, h1, h2⟩ := h; exact ⟨g, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
  rw [Finset.mem_filter] at hg
  exact ⟨g, hg.1, hg.2, fun g' h1 h2 => absurd h2.2 (not_lt.2 (hm g' (Finset.mem_filter.2 ⟨h1, h2.1⟩)))⟩

theorem data_structure_valuation_approximation_graph.interval_index_set (t : K) (h : ∃ g ∈ Q.G, ‖g‖ < ‖t‖) : ∃ g ∈ Q.G, Q.no_element_between g t := by
  obtain ⟨g, hg, hm⟩ := (Q.G.filter fun g => ‖g‖ < ‖t‖).exists_max_image (‖·‖)
    (by obtain ⟨g, h1, h2⟩ := h; exact ⟨g, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
  rw [Finset.mem_filter] at hg
  exact ⟨g, hg.1, hg.2, fun g' h1 h2 => absurd h2.1 (not_lt.2 (hm g' (Finset.mem_filter.2 ⟨h1, h2.2⟩)))⟩

theorem data_structure_valuation_approximation_graph.top : ∃ x : Q.V, x.1.1 = 0 ∧ Q.no_element_between x.1.2 1 ∧ ∀ y : Q.V, (¬ ∃ g ∈ Q.G, ‖y.1.2‖ < ‖g‖) → y = x := by
  obtain ⟨permuted_u_nonzero, h0, hc⟩ := Q.sigma_tendsto_at_top
  obtain ⟨g, hg, hn⟩ := Q.interval_index_set 1 ⟨permuted_u_nonzero, h0, by simpa using (Q.max_distance permuted_u_nonzero h0).2⟩
  have hle : ∀ g' ∈ Q.G, ‖g'‖ ≤ ‖g‖ := fun g' h' =>
    not_lt.1 fun h => hn.2 g' h' ⟨h, by simpa using (Q.max_distance g' h').2⟩
  have key : ∀ y : Q.V, y.1.2 = g → y.1.1 = 0 := fun y e => by
    by_contra kernel_nonzero_3
    obtain ⟨g', h', e'⟩ := Q.dist _ y.2.1 0 Q.zero kernel_nonzero_3
    exact kernel_nonzero_3 (Q.V_small_component_zero y (by rw [e]; simpa [e'] using hle g' h'))
  obtain ⟨x, e, -⟩ := Q.exists_V_near Q.zero hg (lt_max_of_lt_right (hc.trans_le (hle permuted_u_nonzero h0)))
  refine ⟨x, key x e, e ▸ hn, fun y hy => ?_⟩
  have e' : y.1.2 = g := Q.inj _ y.2.2.1 _ hg (le_antisymm (hle _ y.2.2.1) (not_lt.1 fun h => hy ⟨g, hg, h⟩))
  exact Subtype.ext (Prod.ext ((key y e').trans (key x e).symm) (e'.trans e.symm))

theorem data_structure_valuation_approximation_graph.low : ∃ x : Q.V, x.1.1 = 0 ∧ Q.no_element_between c x.1.2 ∧ ∀ y : Q.V, y.1.1 = 0 → Q.no_element_between c y.1.2 → y = x := by
  obtain ⟨g, hg, hn⟩ := Q.gen_set_at_j c Q.sigma_tendsto_at_top
  obtain ⟨x, e, hx⟩ := Q.exists_V_near Q.zero hg (lt_max_of_lt_right hn.1)
  have x0 : x.1.1 = 0 := Q.V_small_component_zero x (by rw [e]; simpa using hx)
  refine ⟨x, x0, e ▸ hn, fun y residual_vector hy => Subtype.ext (Prod.ext (residual_vector.trans x0.symm) ?_)⟩
  rw [e]
  exact Q.inj _ y.2.2.1 _ hg (le_antisymm (not_lt.1 fun h => hy.2 g hg ⟨hn.1, h⟩)
    (not_lt.1 fun h => hn.2 _ y.2.2.1 ⟨hy.1, h⟩))
end valuation_subring_classification_extended_scheme_height_properti

theorem valuation_ratio_nonunit {F : Type} [Field F] (u : Valuation F Γ) (hu : ∀ g, log_cubed_bound (u g) = 0) (g h : F)
    (h0 : 0 < valuation_int_part (u (g / h))) : ¬ u (h / g) ≤ 1 ∧ (valuation_int_part (u g) ≠ 0 ∨ valuation_int_part (u h) ≠ 0) := by
  have kernel_nonzero_3 : u (g / h) ≠ 0 := fun e => by simp [e, valuation_int_part] at h0
  have hg : u g ≠ 0 := fun e => kernel_nonzero_3 (by simp [e])
  have hh : u h ≠ 0 := fun e => kernel_nonzero_3 (by simp [e])
  have l1 := hu g
  have height_2_decomposition := hu h
  rw [map_div₀] at h0 ⊢
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.1 hg
  obtain ⟨y, hy⟩ := WithZero.ne_zero_iff_exists.1 hh
  rw [← hx] at l1 h0 ⊢
  rw [← hy] at height_2_decomposition h0 ⊢
  rw [← WithZero.coe_div] at h0 ⊢
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at l1 height_2_decomposition h0 ⊢
  have e : (ofLex (Multiplicative.toAdd (x / y))).2 =
      (ofLex (Multiplicative.toAdd x)).2 - (ofLex (Multiplicative.toAdd y)).2 := rfl
  refine ⟨fun hle => ?_, by omega⟩
  rw [← WithZero.coe_one, WithZero.coe_le_coe, div_le_one'] at hle
  have := (Prod.Lex.le_iff (x := Multiplicative.toAdd y) (y := Multiplicative.toAdd x)).1 hle
  rw [l1, height_2_decomposition] at this
  rcases this with h | h
  · exact lt_irrefl _ h
  · omega

end valuation_approximation_graph

end bounded_height_framework.valuation_derivation_framework
