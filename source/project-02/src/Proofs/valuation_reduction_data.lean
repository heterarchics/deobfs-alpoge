import Proofs.constrained_solution_lattice

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

open Module
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

structure bijective_point_evaluation_structure {K : Type} [Field K] [Algebra L K] (T : K) (pt : Option L → valuation_subring_data_reduced_basis_valuation L K) : Prop where
  bij : Function.Bijective pt
  inf : ∀ c, (pt none).to_fin_conversion (T - algebraMap L K c) = -1
  fin : ∀ l c, (pt (some l)).to_fin_conversion (T - algebraMap L K c) = if l = c then 1 else 0
  genus_2 : genus_2 L K = 0

variable (L Ω F) in
structure is_data_bundle where
  K : Type
  [field : Field K]
  [alg : Algebra L K]
  [def_X : alg_closed_char_zero_with_transcendental_ext L K]
  X : Frame L K
  pt : Option L → valuation_subring_data_reduced_basis_valuation L K
  line : bijective_point_evaluation_structure X.x pt
  m : Valuation F ℝ≥0
  red : F → K
  z : F
  τ : valuation_subring_data_reduced_basis_valuation Ω F → Option L

attribute [instance] is_data_bundle.field is_data_bundle.alg is_data_bundle.def_X

abbrev is_data_bundle.extend_system (C : is_data_bundle L Ω F) : galois_frame_structure L where
  ι := Unit
  K _ := C.K
  X _ := C.X
  H_dominates_image := id
  pos := ⟨()⟩
  involution_is_identity _ := rfl
  fin := by simp
  other _ h := (h rfl).elim

abbrev is_data_bundle.to_fiber_data (C : is_data_bundle L Ω F) : valuation_reduction_data_reduced_basis_valuation F C.extend_system := ⟨fun _ => C.m, fun _ => C.red, fun _ => C.z⟩

structure is_valid_configuration (b : Valuation Ω ℝ≥0) {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) (β : S.dependent_pair_type) (c : Ω) (C : is_data_bundle L Ω F) : Prop where
  max_distance : M.approx_condition_D b β c
  mid : M.par_valuation_condition b β c C.m
  verts : compatible_valuation_axioms b C.to_fiber_data
  coord : C.z = M.par β / algebraMap Ω F c
  out : ∀ x, M.Over x β → (C.τ x = none ↔ b c < b (x.val (M.par β)))
  dir : ∀ x, M.Over x β → ∀ l, C.τ x = some l ↔ b (x.val (M.par β) / c - algebraMap L Ω l) < 1

namespace galois_frame_structure
variable (S : galois_frame_structure L)

def is_independent_set (E : Finset S.dependent_pair_type) : Prop := ∀ β ∈ E, β ∈ S.count_in_N ∧ S.H_dominates_image β ∉ E

def indexed_field_family {E : Finset S.dependent_pair_type} (C : E → is_data_bundle L Ω F) : S.ι ⊕ E → Type
  | .inl i => S.K i
  | .inr e => (C e).K

instance indexed_field_family_field_instance {E : Finset S.dependent_pair_type} (C : E → is_data_bundle L Ω F) : ∀ i, Field (S.indexed_field_family C i)
  | .inl i => S.field i
  | .inr e => (C e).field

instance indexed_field_family_algebra_instance {E : Finset S.dependent_pair_type} (C : E → is_data_bundle L Ω F) : ∀ i, Algebra L (S.indexed_field_family C i)
  | .inl i => S.alg i
  | .inr e => (C e).alg

instance indexed_field_family_fiber_instance {E : Finset S.dependent_pair_type} (C : E → is_data_bundle L Ω F) : ∀ i, alg_closed_char_zero_with_transcendental_ext L (S.indexed_field_family C i)
  | .inl i => S.def_X i
  | .inr e => (C e).def_X

def sum_map_inl_x {E : Finset S.dependent_pair_type} (C : E → is_data_bundle L Ω F) (β : S.dependent_pair_type) : Σ i, valuation_subring_data_reduced_basis_valuation L (S.indexed_field_family C i) := ⟨.inl β.1, β.2⟩

def inject_extended_element {E : Finset S.dependent_pair_type} (C : E → is_data_bundle L Ω F) (e : E) (l : Option L) : Σ i, valuation_subring_data_reduced_basis_valuation L (S.indexed_field_family C i) :=
  ⟨.inr e, (C e).pt l⟩

structure involution_structure {E : Finset S.dependent_pair_type} (C : E → is_data_bundle L Ω F) where
  H_dominates_image : (Σ i, valuation_subring_data_reduced_basis_valuation L (S.indexed_field_family C i)) → Σ i, valuation_subring_data_reduced_basis_valuation L (S.indexed_field_family C i)
  involution_is_identity : ∀ β, H_dominates_image (H_dominates_image β) = β
  fin : {β | H_dominates_image β ≠ β}.Finite
  other : ∀ β, H_dominates_image β ≠ β → (H_dominates_image β).1 ≠ β.1
  keep : ∀ β, β ∉ E → S.H_dominates_image β ∉ E → H_dominates_image (S.sum_map_inl_x C β) = S.sum_map_inl_x C (S.H_dominates_image β)
  head : ∀ e : E, H_dominates_image (S.sum_map_inl_x C e.1) = S.inject_extended_element C e none
  tail : ∀ e : E, H_dominates_image (S.sum_map_inl_x C (S.H_dominates_image e.1)) = S.inject_extended_element C e (some 0)
  free : ∀ e l, l ≠ 0 → H_dominates_image (S.inject_extended_element C e (some l)) = S.inject_extended_element C e (some l)

def involution_structure.extend_system {S : galois_frame_structure L} {E : Finset S.dependent_pair_type} {C : E → is_data_bundle L Ω F} (I : S.involution_structure C) : galois_frame_structure L where
  ι := S.ι ⊕ E
  K := S.indexed_field_family C
  X | .inl i => S.X i
    | .inr e => (C e).X
  H_dominates_image := I.H_dominates_image
  pos := S.pos.map .inl
  involution_is_identity := I.involution_is_identity
  fin := I.fin
  other := I.other

def involution_structure.to_fiber_data {S : galois_frame_structure L} {E : Finset S.dependent_pair_type} {C : E → is_data_bundle L Ω F} (I : S.involution_structure C) (V : valuation_reduction_data_reduced_basis_valuation F S) : valuation_reduction_data_reduced_basis_valuation F I.extend_system where
  v := Sum.elim V.v fun e => (C e).m
  red | .inl i => V.red i
      | .inr e => (C e).red
  z := Sum.elim V.z fun e => (C e).z

def next (T : Set S.ι) (β : S.dependent_pair_type) : S.dependent_pair_type := if (S.H_dominates_image β).1 ∈ T then S.tail_span β else S.H_dominates_image β

structure small_set_condition (T : Set S.ι) : Prop where
  small : ∀ i ∈ T, genus_2 L (S.K i) = 0 ∧ (S.val i = 1 ∨ S.val i = 2)
  union_translated_tiles : S.eventually_proj_converges T
  two_element_finset : ∀ β ∈ S.count_in_N, (S.H_dominates_image β).1 ∈ T → S.tail_span β ≠ β → (S.tail_span β).1 ≠ β.1

def subtype_to_base (T : Set S.ι) (β : Σ i : {i // i ∉ T}, valuation_subring_data_reduced_basis_valuation L (S.K i.1)) : S.dependent_pair_type := ⟨β.1.1, β.2⟩

structure restricted_involution_structure (T : Set S.ι) where
  H_dominates_image : (Σ i : {i // i ∉ T}, valuation_subring_data_reduced_basis_valuation L (S.K i.1)) → Σ i : {i // i ∉ T}, valuation_subring_data_reduced_basis_valuation L (S.K i.1)
  pos : Nonempty {i // i ∉ T}
  involution_is_identity : ∀ β, H_dominates_image (H_dominates_image β) = β
  fin : {β | H_dominates_image β ≠ β}.Finite
  other : ∀ β, H_dominates_image β ≠ β → (H_dominates_image β).1 ≠ β.1
  spec : ∀ β, S.subtype_to_base T (H_dominates_image β) = S.next T (S.subtype_to_base T β)

def restricted_involution_structure.extend_system {S : galois_frame_structure L} {T : Set S.ι} (D : S.restricted_involution_structure T) : galois_frame_structure L where
  ι := {i // i ∉ T}
  K i := S.K i.1
  X i := S.X i.1
  H_dominates_image := D.H_dominates_image
  pos := D.pos
  involution_is_identity := D.involution_is_identity
  fin := D.fin
  other := D.other

def degree_nonneg_condition : Prop := ∀ i, 0 ≤ S.d i ∧ (S.d i = 0 → genus_2 L (S.K i) = 0)

end galois_frame_structure

namespace reduction_problem_data
variable {S S' : galois_frame_structure L} (M : reduction_problem_data Ω F S)

def involution_group (i : S.ι) (x : valuation_subring_data_reduced_basis_valuation Ω F) : Prop := ∃ γ : S.dependent_pair_type, γ.1 = i ∧ M.Over x γ

def degree_constraint (b : Valuation Ω ℝ≥0) (β : S.dependent_pair_type) (m : Valuation F ℝ≥0) : Prop :=
  ∃ c, c ≠ 0 ∧ 2 * neg_log (b c) = M.edge_length β ∧ M.par_valuation_condition b β c m

def involution_pairing_property (j : FieldIsomorphism Ω F F) : Prop := ∀ i, ∃ i', ∀ f, M.v i' (j.σ f) = M.v i f

def power_condition : Prop := ∀ β a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.H_dominates_image β).1 (c' • a) = 1 →
  ∑ᶠ (x) (_ : M.Over x β), x.to_fin_conversion a = β.2.to_fin_conversion (M.red β.1 (c • a)) +
    if β ∈ S.count_in_N then (S.H_dominates_image β).2.to_fin_conversion (M.red (S.H_dominates_image β).1 (c' • a)) else 0

def sieve_parameter_conditions (b : Valuation Ω ℝ≥0) : Prop := ∀ β, M.par β ∈ M.computable_with_exp_bound β ∧ β.2.to_fin_conversion (M.red β.1 (M.par β)) = 1 ∧
  (β ∈ S.count_in_N → ∃ c, c ≠ 0 ∧ b c < 1 ∧ M.par β * M.par (S.H_dominates_image β) = algebraMap Ω F c)

def special_inverse_set (b : Valuation Ω ℝ≥0) : Prop :=
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → ∃ β, ∀ a ∈ M.computable_with_exp_bound β, w a ≤ 1

def inverse_approximation_property (M' : reduction_problem_data Ω F S') (e : S.dependent_pair_type ≃ S'.dependent_pair_type) : Prop := ∀ β, M'.v (e β).1 = M.v β.1 ∧ ∀ f, M.v β.1 f ≤ 1 →
  (e β).2.to_fin_conversion (M'.red (e β).1 f) = β.2.to_fin_conversion (M.red β.1 f) ∧ (e β).2.val (M'.red (e β).1 f) = β.2.val (M.red β.1 f)

def has_rational_expansion (β : S.dependent_pair_type) (p : F) : Prop :=
  (∀ x, M.involution_group (S.H_dominates_image β).1 x → x.upper_tail_sup 0 p) ∧ M.v β.1 p = 1 ∧ β.2.to_fin_conversion (M.red β.1 p) = 1

structure model_morphism_structure (M' : reduction_problem_data Ω F S') where
  ι : S.ι ↪ S'.ι
  up : S.dependent_pair_type ↪ S'.dependent_pair_type
  fst : ∀ β, (up β).1 = ι β.1
  surjective_cover : ∀ (β' : S'.dependent_pair_type) i, β'.1 = ι i → ∃ β, up β = β'
  genus_2 : ∀ i, genus_2 L (S'.K (ι i)) = genus_2 L (S.K i)
  v : ∀ i, M'.v (ι i) = M.v i
  ord : ∀ β a, (up β).2.to_fin_conversion (M'.red (up β).1 a) = β.2.to_fin_conversion (M.red β.1 a)

def minimal_poly_product {T : Set S.ι} (D : S.restricted_involution_structure T) (sp : valuation_subring_data_reduced_basis_valuation Ω F → D.extend_system.dependent_pair_type) (p : S.dependent_pair_type → F) : reduction_problem_data Ω F D.extend_system where
  v i := M.v i.1
  red i := M.red i.1
  z i := M.z i.1
  sp := sp
  par β := if (S.H_dominates_image (S.subtype_to_base T β)).1 ∈ T then p (S.subtype_to_base T β) else M.par (S.subtype_to_base T β)

def extend_model_from_indexed_family {E : Finset S.dependent_pair_type} {C : E → is_data_bundle L Ω F} (I : S.involution_structure C) (sp : valuation_subring_data_reduced_basis_valuation Ω F → I.extend_system.dependent_pair_type) (p : I.extend_system.dependent_pair_type → F) :
    reduction_problem_data Ω F I.extend_system := { I.to_fiber_data M.tovaluation_reduction_data_reduced_basis_valuation with sp := sp, par := p }

end reduction_problem_data

variable (L) in
def ext_is_good (b : Valuation Ω ℝ≥0) (j : FieldIsomorphism Ω F F) : Prop :=
  (∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c) ∧ ∀ c, b (j.τ c) = b c

structure cut_extension_property {S S' : galois_frame_structure L} {M : reduction_problem_data Ω F S} {M' : reduction_problem_data Ω F S'} (e : M.model_morphism_structure M') (E : Finset S.dependent_pair_type)
    (new : S.dependent_pair_type → S'.ι) : Prop where
  all : ∀ i', (∃ i, e.ι i = i') ∨ ∃ β ∈ E, new β = i'
  exists_independent_single_family : ∀ β ∈ E, (∀ i, e.ι i ≠ new β) ∧ genus_2 L (S'.K (new β)) = 0 ∧ S'.val (new β) = 2
  inj : Set.InjOn new E
  nodes : ∀ β, e.up β ∈ S'.count_in_N ↔ β ∈ S.count_in_N
  val : ∀ i, S'.val (e.ι i) = S.val i
  keep : ∀ β, β ∉ E → S.H_dominates_image β ∉ E → S'.H_dominates_image (e.up β) = e.up (S.H_dominates_image β)
  cut : ∀ β ∈ E, (S'.H_dominates_image (e.up β)).1 = new β ∧ (S'.H_dominates_image (e.up (S.H_dominates_image β))).1 = new β
  par : ∀ β, M'.par (e.up β) = M.par β

structure indexed_family_extension_property {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) {E : Finset S.dependent_pair_type} {C : E → is_data_bundle L Ω F} (I : S.involution_structure C)
    (sp : valuation_subring_data_reduced_basis_valuation Ω F → I.extend_system.dependent_pair_type) (p : I.extend_system.dependent_pair_type → F) : Prop where
  keep : ∀ β, β ∉ E → S.H_dominates_image β ∉ E → ∀ x, (M.extend_model_from_indexed_family I sp p).Over x (S.sum_map_inl_x C β) ↔ M.Over x β
  cut : ∀ e l x, (M.extend_model_from_indexed_family I sp p).Over x (S.inject_extended_element C e l) ↔ M.Over x e.1 ∧ (C e).τ x = l
  sum_map_inl_x : ∀ β, p (S.sum_map_inl_x C β) = M.par β
  inf : ∀ e, p (S.inject_extended_element C e none) = (C e).z⁻¹
  fin : ∀ e l, p (S.inject_extended_element C e (some l)) = (C e).z - algebraMap Ω F (algebraMap L Ω l)
  nodes : (∀ β, S.sum_map_inl_x C β ∈ I.extend_system.count_in_N ↔ β ∈ S.count_in_N) ∧
    ∀ e l, S.inject_extended_element C e l ∈ I.extend_system.count_in_N ↔ l = none ∨ l = some 0
  cases : ∀ β' : I.extend_system.dependent_pair_type, (∃ β, β' = S.sum_map_inl_x C β) ∨ ∃ e l, β' = S.inject_extended_element C e l

end bounded_height_framework.reduced_basis_valuation
