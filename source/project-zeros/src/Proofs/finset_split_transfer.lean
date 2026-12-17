module
public import Proofs.finset_update_family
public import Proofs.zmod_crt_bijection

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.crt_finset_split_transfer
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.finset_update_and_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem cast_congruence_eq {D : Type} [Fintype D] {a b : ℕ} (hab : a = b) (h : (product_finite_type → vec_mod_q D a) = (product_finite_type → vec_mod_q D b))
    (f : product_finite_type → vec_mod_q D a) (o : product_finite_type) : cast h f o = cast (congrArg (vec_mod_q D) hab) (f o) := by
  subst hab; rfl

def finset_split_equiv {D : Type} {κ : Type} [DecidableEq κ] (S : Finset κ) (N N' : κ → ℕ) :
    (∀ α, vec_mod_q D (finset_update S N N' α)) ≃ ((a : {α // α ∈ S}) → vec_mod_q D (N' a)) × ((a : {α // α ∉ S}) → vec_mod_q D (N a)) where
  toFun f := (fun a => cast (by simp [finset_update, a.2]) (f a), fun a => cast (by simp [finset_update, a.2]) (f a))
  invFun p α := if h : α ∈ S then cast (by simp [finset_update, h]) (p.1 ⟨α, h⟩) else cast (by simp [finset_update, h]) (p.2 ⟨α, h⟩)
  left_inv f := by
    funext α
    by_cases h : α ∈ S <;> simp [h, cast_cast]
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    refine Prod.ext ?_ ?_
    · funext a; simp [a.2, cast_cast]
    · funext a; simp [a.2, cast_cast]

theorem eq_equiv_symm (w : main_construction_data_additive_combinatorics_sieve L) {κ : Type} [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    (Y : ∀ α, product_finite_type → vec_mod_q w.D (N α)) (Y' : ∀ α, product_finite_type → vec_mod_q w.D (N' α)) :
    (fun o α => finset_update_family_cast w S Y Y' α o) =
      fun o => (finset_split_equiv S N N').symm ((fun (a : {α // α ∈ S}) => Y' a o), fun (a : {α // α ∉ S}) => Y a o) := by
  funext o α
  by_cases h : α ∈ S
  · simp only [finset_update_family_cast, h, dif_pos, finset_split_equiv, Equiv.coe_fn_symm_mk]
    exact cast_congruence_eq (by simp [finset_update, h]) _ _ _
  · simp only [finset_update_family_cast, h, dif_neg, not_false_eq_true, finset_split_equiv, Equiv.coe_fn_symm_mk]
    exact cast_congruence_eq (by simp [finset_update, h]) _ _ _

theorem transfer_via_split (w : main_construction_data_additive_combinatorics_sieve L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (N' α)] (Y : ∀ α, product_finite_type → vec_mod_q w.D (N α)) (Y' : ∀ α, product_finite_type → vec_mod_q w.D (N' α))
    {Θ : Type} [Fintype Θ] (V : product_finite_type → Θ)
    (h : uniform_random_variable (shifted_pair (shifted_pair (fun o (a : {α // α ∈ S}) => Y' a o) (fun o (a : {α // α ∉ S}) => Y a o)) V)) :
    uniform_random_variable (shifted_pair (fun o α => finset_update_family_cast w S Y Y' α o) V) := by
  have h' := independent_family_measure.indep_equiv_map h ((finset_split_equiv S N N').symm.prodCongr (Equiv.refl Θ))
  rw [eq_equiv_symm w S Y Y']
  exact h'

theorem transfer_without_V (w : main_construction_data_additive_combinatorics_sieve L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (N' α)] (Y : ∀ α, product_finite_type → vec_mod_q w.D (N α)) (Y' : ∀ α, product_finite_type → vec_mod_q w.D (N' α))
    (h : uniform_random_variable (shifted_pair (fun o (a : {α // α ∈ S}) => Y' a o) (fun o (a : {α // α ∉ S}) => Y a o))) :
    uniform_random_variable (fun o α => finset_update_family_cast w S Y Y' α o) := by
  have h' := independent_family_measure.indep_equiv_map h (finset_split_equiv S N N').symm
  rw [eq_equiv_symm w S Y Y']
  exact h'

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.crt_finset_split_transfer
