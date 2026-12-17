import Proofs.irreducible_component_dimension_2

set_option autoImplicit false
namespace theta_series_lie_algebra
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (is_toric_image_set : Set A → Prop)

def def_maximal_existence : Prop := ∀ V, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 V → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧ (∀ Q ∈ 𝒬, is_toric_image_set Q ∧ Q ⊆ V) ∧
  ∀ S, is_toric_image_set S → S ⊆ V → ∃ Q ∈ 𝒬, S ⊆ Q
def dimension_decrease_covering : Prop := ∀ V S, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 V → IsLeast {S | is_toric_image_set S ∧ V ⊆ S} S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
  (∀ Q ∈ 𝒬, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 Q ∧ Q ⊂ V) ∧ ∀ T, is_toric_image_set T → dim X 𝓕 T + dim X 𝓕 V < dim X 𝓕 S → V ∩ T ⊆ ⋃₀ 𝒬

variable {X 𝓕 is_toric_image_set} {R : A → A → Prop} {N : ℕ}
theorem ring_like_structure_on_relation.sub_2 {W : Set A} (h : ring_like_structure_on_relation X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ a => a.1
theorem greatest_dim_upper_bound (hb : IsGreatest (irreducible_chain_indices X 𝓕 X) N) (W : Set A) : N ∈ upperBounds (irreducible_chain_indices X 𝓕 W) :=
  fun _ ⟨c, a, b⟩ => hb.2 ⟨c, a, fun i => ⟨(b i).1, (b i).1.1.sub_2⟩⟩
theorem dim_monotone (hb : IsGreatest (irreducible_chain_indices X 𝓕 X) N) {W W' : Set A} (h : W ⊆ W') : dim X 𝓕 W ≤ dim X 𝓕 W' :=
  csSup_le' fun _ ⟨c, a, b⟩ => le_csSup ⟨N, greatest_dim_upper_bound hb W'⟩ ⟨c, a, fun i => ⟨(b i).1, (b i).2.trans h⟩⟩
theorem strict_subset_increases_dim (hb : IsGreatest (irreducible_chain_indices X 𝓕 X) N) {W W' : Set A} (hW : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) (hW' : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W')
    (h : W ⊂ W') : dim X 𝓕 W < dim X 𝓕 W' := by
  obtain ⟨c, a, b⟩ : dim X 𝓕 W ∈ irreducible_chain_indices X 𝓕 W := Nat.sSup_mem
    ⟨0, fun _ => W, fun i j e => absurd e (by omega), fun _ => ⟨hW, subset_rfl⟩⟩ ⟨N, greatest_dim_upper_bound hb W⟩
  refine le_csSup ⟨N, greatest_dim_upper_bound hb W'⟩ ⟨Fin.snoc c W', Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using (b _).2.trans_ssubset h
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact a i.castSucc_lt_succ
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hW'
    · simpa using ⟨(b i).1, (b i).2.trans h.subset⟩
theorem codimension_formula (hb : IsGreatest (irreducible_chain_indices X 𝓕 X) N) {W S : Set A} (h : IsLeast {S | is_toric_image_set S ∧ W ⊆ S} S) :
    codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W = dim X 𝓕 S - dim X 𝓕 W := by
  have : IsLeast {n | ∃ S, is_toric_image_set S ∧ W ⊆ S ∧ dim X 𝓕 S = n} (dim X 𝓕 S) :=
    ⟨⟨S, h.1.1, h.1.2, rfl⟩, fun n ⟨T, a, b, c⟩ => c ▸ dim_monotone hb (h.2 ⟨a, b⟩)⟩
  rw [codimension_irreducible_component_dimension_3, this.csInf_eq]
theorem exists_extension_with_bounded_dim (hb : IsGreatest (irreducible_chain_indices X 𝓕 X) N) {V P : Set A} (hP : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 P) (h : P ⊆ V) :
    ∃ W, is_maximal_irreducible_in X 𝓕 is_toric_image_set V W ∧ P ⊆ W ∧ codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W ≤ codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set P := by
  have extract_witness_from_existential_bounded_field_degree_framework : BddAbove (dim X 𝓕 '' {W | is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W ∧ W ⊆ V ∧ P ⊆ W ∧ codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W ≤ codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set P}) :=
    ⟨N, by rintro _ ⟨W, -, rfl⟩; exact csSup_le' (greatest_dim_upper_bound hb W)⟩
  obtain ⟨W, ⟨a, b, c, d⟩, e⟩ := Nat.sSup_mem (Set.Nonempty.image _ ⟨P, by exact ⟨hP, h, subset_rfl, le_rfl⟩⟩) extract_witness_from_existential_bounded_field_degree_framework
  refine ⟨W, ⟨a, b, fun W' x y z => not_le.1 fun hn => ?_⟩, c, d⟩
  exact absurd (le_csSup extract_witness_from_existential_bounded_field_degree_framework ⟨W', ⟨x, z, c.trans y.subset, hn.trans d⟩, rfl⟩) (e ▸ not_le.2 (strict_subset_increases_dim hb a x y))

theorem small_leading_coefficient.relation_implies_property (h : small_leading_coefficient X 𝓕 is_toric_image_set R N) : def_maximal_existence X 𝓕 is_toric_image_set := by
  obtain ⟨⟨-, -, h1, hb, h2⟩, h3, -⟩ := h
  refine fun V hV => ⟨_, (h3 V hV).subset (fun _ a => a.1 : {W | is_maximal_irreducible_in X 𝓕 is_toric_image_set V W ∧ is_toric_image_set W} ⊆ _),
    fun Q a => ⟨a.2, a.1.2.1⟩, fun S a b => ?_⟩
  obtain ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := exists_extension_with_bounded_dim (is_toric_image_set := is_toric_image_set) hb (h1 S a) b
  obtain ⟨T, hT⟩ := h2 W w_of_EE_identity.1
  rw [codimension_formula hb hT, codimension_formula hb (S := S) ⟨⟨a, subset_rfl⟩, fun _ x => x.2⟩] at W_cubed_zero
  refine ⟨W, ⟨w_of_EE_identity, ?_⟩, w_of_WEx_identity⟩
  by_cases e : W = T
  · exact e ▸ hT.1.1
  · have := strict_subset_increases_dim hb w_of_EE_identity.1 (h1 T hT.1.1) (hT.1.2.ssubset_of_ne e)
    omega
theorem small_leading_coefficient.reflexive_relation_implies_property (h : small_leading_coefficient X 𝓕 is_toric_image_set R N) (hR : ∀ p ∈ X, R p p) : dimension_decrease_covering X 𝓕 is_toric_image_set := by
  obtain ⟨⟨h0, hc, h1, hb, h2⟩, h3, -⟩ := h
  refine fun V S hV hS => ⟨_, (h3 V hV).subset (fun _ a => a.1 : {W | is_maximal_irreducible_in X 𝓕 is_toric_image_set V W ∧ W ≠ V} ⊆ _),
    fun Q a => ⟨a.1.1, a.1.2.1.ssubset_of_ne a.2⟩, fun T a b p hp => ?_⟩
  have sub : ∀ W, ring_like_structure_on_relation X 𝓕 W → p ∈ W → relation_image_theta_series_lie_algebra R {p} ⊆ W := fun W x y q ⟨p', integer_matrix_one, total_scale⟩ => hc W x ▸ ⟨p', integer_matrix_one ▸ y, total_scale⟩
  have hP := h0 p (hV.1.sub_2 hp.1)
  obtain ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := exists_extension_with_bounded_dim (is_toric_image_set := is_toric_image_set) hb hP (sub V hV.1 hp.1)
  obtain ⟨T', hT⟩ := h2 _ hP
  have := dim_monotone hb (hT.2 ⟨a, sub T (h1 T a).1 hp.2⟩)
  refine ⟨W, ⟨w_of_EE_identity, fun e => ?_⟩, w_of_WEx_identity ⟨p, rfl, hR p (hV.1.sub_2 hp.1)⟩⟩
  rw [e, codimension_formula hb hS, codimension_formula hb hT] at W_cubed_zero
  omega
end theta_series_lie_algebra
