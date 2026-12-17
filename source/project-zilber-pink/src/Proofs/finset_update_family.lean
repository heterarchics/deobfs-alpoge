module
public import Proofs.norm_coverage_condition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.finset_update_and_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def finset_update {κ : Type} [DecidableEq κ] (S : Finset κ) (N N' : κ → ℕ) (α : κ) : ℕ :=
  if α ∈ S then N' α else N α

instance finset_update.finset_update_nezero {κ : Type} [DecidableEq κ] (S : Finset κ) (N N' : κ → ℕ) [∀ α, NeZero (N α)]
    [∀ α, NeZero (N' α)] (α : κ) : NeZero (finset_update S N N' α) :=
  ⟨by unfold finset_update; split_ifs <;> exact NeZero.ne _⟩

def finset_update_family_cast (w : main_construction_data_additive_combinatorics_sieve L) {κ : Type} [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    (Y : ∀ α, saturation_set → uniform_ball w.D (N α)) (Y' : ∀ α, saturation_set → uniform_ball w.D (N' α)) :
    ∀ α, saturation_set → uniform_ball w.D (finset_update S N N' α) :=
  fun α => if h : α ∈ S then cast (by simp [finset_update, h]) (Y' α) else cast (by simp [finset_update, h]) (Y α)

def compose_shifted_family (w : main_construction_data_additive_combinatorics_sieve L) {κ ν : Type} {algebraic_closure_Q_in_C : ν → ℕ} (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)) (pos : κ → ν) {ω : ℕ}
    (W : κ → saturation_set → uniform_ball w.D ω) (α : κ) : saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C (pos α)) :=
  w.elementary_row_map 1 (X (pos α)) fun o => -w.twisted_module_map 1 (W α) o

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.finset_update_and_approximation
