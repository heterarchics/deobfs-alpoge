import Proofs.laurent_series_valuation_4
import Proofs.orthogonal_basis_norm

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

open Module
open scoped NNReal Classical

structure galois_frame_structure (L : Type) [Field L] where
  ι : Type
  [fint : Fintype ι]
  K : ι → Type
  [field : ∀ i, Field (K i)]
  [alg : ∀ i, Algebra L (K i)]
  [def_X : ∀ i, alg_closed_char_zero_with_transcendental_ext L (K i)]
  X : ∀ i, Frame L (K i)
  H_dominates_image : (Σ i, valuation_subring_data_reduced_basis_valuation L (K i)) → Σ i, valuation_subring_data_reduced_basis_valuation L (K i)
  pos : Nonempty ι
  involution_is_identity : ∀ β, H_dominates_image (H_dominates_image β) = β
  fin : {β | H_dominates_image β ≠ β}.Finite
  other : ∀ β, H_dominates_image β ≠ β → (H_dominates_image β).1 ≠ β.1

attribute [instance] galois_frame_structure.fint galois_frame_structure.field galois_frame_structure.alg galois_frame_structure.def_X

namespace galois_frame_structure
variable {L : Type} [Field L] (S : galois_frame_structure L)

abbrev n : ℕ := Fintype.card S.ι

def group_action_transitive : Prop := ∀ s : Set S.ι, s.Nonempty → (∀ β : Σ i, valuation_subring_data_reduced_basis_valuation L (S.K i), β.1 ∈ s → (S.H_dominates_image β).1 ∈ s) → s = Set.univ

abbrev dependent_pair_type : Type := Σ i, valuation_subring_data_reduced_basis_valuation L (S.K i)

def count_in_N : Finset S.dependent_pair_type := S.fin.toFinset

def indicator_divisor (i : S.ι) : divisor_data L (S.K i) := .witt_vector_curry fun P => if ⟨i, P⟩ ∈ S.count_in_N then 1 else 0

def d (i : S.ι) : ℤ := ((S.X i).K + S.indicator_divisor i).degree_2

def gen (β : S.dependent_pair_type) : S.K β.1 := (if β ∈ S.count_in_N then β.2.frame_K_of_other_place else 1) / (S.X β.1).D β.2.frame_K_of_other_place

def poly_degree_bound_structure (n : ℤ) (E : ∀ i, divisor_data L (S.K i)) : Submodule L (∀ i, S.K i) :=
  .span L {q | (∀ i, q i ∈ (S.X i).R n (n • S.indicator_divisor i + E i)) ∧ ∀ β ∈ S.count_in_N,
    β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.H_dominates_image β).2.val (q (S.H_dominates_image β).1 * S.gen (S.H_dominates_image β) ^ n)}

def degree_parity_condition : Prop := (∀ i, 0 ≤ S.d i ∧ (S.d i = 0 → genus_2 L (S.K i) = 0)) ∧
  ∀ β ∈ S.count_in_N, S.d β.1 = 0 ↔ 0 < S.d (S.H_dominates_image β).1

def two_element_finset : Finset S.dependent_pair_type := S.count_in_N.filter fun β => 0 < S.d β.1

def tail_span (β : S.dependent_pair_type) : S.dependent_pair_type :=
  if h : ∃ β' ∈ S.count_in_N, β' ≠ β ∧ (S.H_dominates_image β').1 = (S.H_dominates_image β).1 then h.choose else β

end galois_frame_structure

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

variable (F) in
structure valuation_reduction_data_reduced_basis_valuation (S : galois_frame_structure L) where
  v : S.ι → Valuation F ℝ≥0
  red : ∀ i, F → S.K i
  z : S.ι → F

variable (Ω F) in
structure reduction_problem_data (S : galois_frame_structure L) extends valuation_reduction_data_reduced_basis_valuation F S where
  sp : valuation_subring_data_reduced_basis_valuation Ω F → S.dependent_pair_type
  par : S.dependent_pair_type → F

namespace reduction_problem_data
variable {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) (X : Frame Ω F)

def Over (x : valuation_subring_data_reduced_basis_valuation Ω F) (β : S.dependent_pair_type) : Prop := M.sp x = β ∨ M.sp x = S.H_dominates_image β

def computable_with_exp_bound (β : S.dependent_pair_type) : Set F := {a | (∀ x, M.Over x β → x.upper_tail_sup 0 a) ∧ M.v β.1 a ≤ 1 ∧ M.v (S.H_dominates_image β).1 a ≤ 1}

def edge_length (β : S.dependent_pair_type) : ℝ := neg_log (M.v (S.H_dominates_image β).1 (M.par β))

def chain_property (β : S.dependent_pair_type) : ℝ := M.edge_length β + M.edge_length (S.tail_span β)

def sum_phi : ℝ := (∑ β ∈ S.count_in_N, M.edge_length β) / 2

def gen (β : S.dependent_pair_type) : F := (if β ∈ S.count_in_N then M.par β else 1) / X.D (M.par β)

def minimal_bound_implies_main (n : ℤ) (i : S.ι) (q : F) : ℝ≥0 := M.v i (q / X.D (M.z i) ^ n)

def scaled_reduction (n : ℤ) (q : F) (i : S.ι) : S.K i := M.red i (q / X.D (M.z i) ^ n)

def push (E : divisor_data Ω F) (i : S.ι) : divisor_data L (S.K i) :=
  .witt_vector_curry fun P => E.sum fun x k => if M.sp x = ⟨i, P⟩ then k else 0

end reduction_problem_data

structure compatible_valuation_axioms (b : Valuation Ω ℝ≥0) {S : galois_frame_structure L} (M : valuation_reduction_data_reduced_basis_valuation F S) : Prop where
  ext : ∀ i c, M.v i (algebraMap Ω F c) = b c
  inj : Function.Injective M.v
  cast_zmod_add : ∀ i f f', M.v i f ≤ 1 → M.v i f' ≤ 1 → M.red i (f + f') = M.red i f + M.red i f'
  cast_zmod_mul : ∀ i f f', M.v i f ≤ 1 → M.v i f' ≤ 1 → M.red i (f * f') = M.red i f * M.red i f'
  extend_valuation_algebra_map : ∀ i c, M.red i (algebraMap Ω F (algebraMap L Ω c)) = algebraMap L (S.K i) c
  extend_valuation_zero : ∀ i f, M.v i f ≤ 1 → (M.red i f = 0 ↔ M.v i f < 1)
  reduced_surjective : ∀ i y, ∃ f, M.v i f ≤ 1 ∧ M.red i f = y
  frame : ∀ i, M.v i (M.z i) ≤ 1 ∧ M.red i (M.z i) = (S.X i).x

structure full_reduction_structure_axioms (X : Frame Ω F) (b : Valuation Ω ℝ≥0) {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) : Prop
    extends compatible_valuation_axioms b M.tovaluation_reduction_data_reduced_basis_valuation where
  group : ∀ i f, ∃ c, M.v i f = b c
  shift_deriv : ∀ i (a : Derivation ℤ F F), (∀ c, M.v i (a (algebraMap Ω F c)) ≤ b c) → M.v i (a (M.z i)) ≤ 1 →
    ∀ f, M.v i (a f) ≤ M.v i f
  is_match_at : ∀ β, ∃ x, M.Over x β
  value : ∀ β, ∀ a ∈ M.computable_with_exp_bound β, β.2.upper_tail_sup 0 (M.red β.1 a) ∧
    ∀ x, M.Over x β → b (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) < 1
  lift : ∀ (β : S.dependent_pair_type) y, β.2.upper_tail_sup 0 y → ∃ a ∈ M.computable_with_exp_bound β, M.red β.1 a = y ∧
    (β ∈ S.count_in_N → M.red (S.H_dominates_image β).1 a = algebraMap L _ (β.2.val y))
  slope : ∀ β a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.H_dominates_image β).1 (c' • a) = 1 →
    ∑ᶠ (x) (_ : M.Over x β), x.to_fin_conversion a = β.2.to_fin_conversion (M.red β.1 (c • a)) +
      if β ∈ S.count_in_N then (S.H_dominates_image β).2.to_fin_conversion (M.red (S.H_dominates_image β).1 (c' • a)) else 0
  par : ∀ β, M.par β ∈ M.computable_with_exp_bound β ∧ β.2.to_fin_conversion (M.red β.1 (M.par β)) = 1 ∧
    (β ∈ S.count_in_N → ∃ c, c ≠ 0 ∧ b c < 1 ∧ M.par β * M.par (S.H_dominates_image β) = algebraMap Ω F c)
  centre : ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → ∃ β, ∀ a ∈ M.computable_with_exp_bound β, w a ≤ 1
  count : 2 * (genus_2 Ω F + S.n) = 2 * ∑ i, genus_2 L (S.K i) + S.count_in_N.card + 2
  dim : ∀ (s : S.ι → F) (W : Submodule Ω F), s ≠ 0 → Module.Finite Ω W →
    has_orthogonal_basis b (fun q => Finset.univ.sup fun i => M.v i (q * s i)) W

def valuation_subring_condition_Frame (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (z : F) : Prop :=
  ∀ c, w (algebraMap Ω F c) = b c ∧ w (z - algebraMap Ω F c) = max 1 (b c)

def frame_sup_norm_reduced_basis_valuation (X : Frame Ω F) (n : ℤ) (b : Valuation Ω ℝ≥0) (q : F) : ℝ≥0 :=
  sSup {s | ∃ w z, valuation_subring_condition_Frame b w z ∧ s = w (q / X.D z ^ n)}

variable (L) in
def delta (X : Frame Ω F) (b : Valuation Ω ℝ≥0) : ℝ :=
  sInf {s | ∃ (S : galois_frame_structure L) (M : reduction_problem_data Ω F S), full_reduction_structure_axioms X b M ∧ S.degree_parity_condition ∧ s = M.sum_phi}

structure good_module_data (X : Frame Ω F) (b : Valuation Ω ℝ≥0) {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) (β : S.dependent_pair_type) (η : ℝ)
    (m : Valuation F ℝ≥0) (x y : F) (c : Ω) (A : Subring F) : Prop where
  size : c ≠ 0 ∧ b c < 1 ∧ M.chain_property β - η ≤ 2 * neg_log (b c) ∧ 2 * neg_log (b c) ≤ M.chain_property β
  mul : x * y = algebraMap Ω F (c ^ 2)
  val_ev_dominated_by_const : valuation_subring_condition_Frame b m (x / algebraMap Ω F c)
  le : ∀ a ∈ A, m a ≤ 1
  split : ∀ a ∈ A, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ A, ∃ a'' ∈ A, a = algebraMap Ω F e + x * a' + y * a''
  shift_deriv : ∀ f, m (x * X.D f / X.D x) ≤ m f
  energy_vector : ∀ W : Submodule Ω F, Module.Finite Ω W → has_orthogonal_basis b m W
  form : ∀ n ≥ (2 : ℤ), ∀ q ∈ X.R n 0, frame_sup_norm_reduced_basis_valuation X n b q ≤ 1 → q * (x / X.D x) ^ n ∈ A ∧
    (M.scaled_reduction X n q β.1 ≠ 0 →
      neg_log (m (q * (x / X.D x) ^ n)) ≤ β.2.to_fin_conversion (M.scaled_reduction X n q β.1 * S.gen β ^ n) * ((M.chain_property β + η) / 2))

variable (L F) in
structure derivation_interpolation_data (t : Ω) where
  N : finite_intermediate_fields L t
  X : Frame Ω F
  ρ : (Ω ≃ₐ[N.1] Ω) →* (F ≃+* F)
  aeval_intertwining : ∀ γ c, ρ γ (algebraMap Ω F c) = algebraMap Ω F (γ c)
  fix : ∀ γ, ρ γ X.x = X.x
  cont : ∀ f, ∃ N' : finite_intermediate_fields L t, ∀ γ, (∀ a ∈ N'.1, γ a = a) → ρ γ f = f

namespace derivation_interpolation_data
variable {t : Ω} (C : derivation_interpolation_data L F t)

def ν (n : ℤ) (b : ring_hom_data L t) : F → ℝ≥0 := frame_sup_norm_reduced_basis_valuation C.X n b.1

def is_fixed_by_group_element (b : ring_hom_data L t) {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) : Prop :=
  ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.row_op_closed_property γ b → ∀ i, ∃ j, ∀ f, M.v j (C.ρ γ f) = M.v i f

def good_function_structure_probabilistic_independence_bounds (b : ring_hom_data L t) : Prop := ∃ (S : galois_frame_structure L) (M : reduction_problem_data Ω F S), full_reduction_structure_axioms C.X b.1 M ∧ S.count_in_N = ∅ ∧
  ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.row_op_closed_property γ b → ∀ i f, M.v i f ≤ 1 → M.v i (C.ρ γ f - f) < 1

def hat (n : ℤ) (b : ring_hom_data L t) : F → ℝ≥0 := norm_closure b.1 {q | q ∈ C.X.R n 0 ∧ (∀ γ, C.ρ γ q = q) ∧ C.ν n b q ≤ 1}

def ultrametric_delta_infimum : ℝ := step_mean fun b : ring_hom_data L t => delta L C.X b.1

def la : ℝ := (volume_of_submodule (C.ν 2) (C.X.R 2 0) + C.ultrametric_delta_infimum) / 13

def scaled_la_minus_delta : ℝ := 12 * C.la - C.ultrametric_delta_infimum

end derivation_interpolation_data

def frame_deriv_sum (X : Frame Ω F) (a : Derivation ℤ F F) (q : F) : Ω := ∑ᶠ P : valuation_subring_data_reduced_basis_valuation Ω F, X.residue_map_abbrev P (q * a P.frame_K_of_other_place / X.D P.frame_K_of_other_place)

def good_element_condition_growth_sequence_moments (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F) : Prop := ∀ c, a (algebraMap Ω F c) = algebraMap Ω F (d c)

def frame_separates_derivations (X : Frame Ω F) : Prop :=
  ∀ q ∈ X.R 2 0, (∀ (d : Derivation ℤ Ω Ω) a, good_element_condition_growth_sequence_moments d a → frame_deriv_sum X a q = 0) → q = 0

end bounded_height_framework.reduced_basis_valuation
