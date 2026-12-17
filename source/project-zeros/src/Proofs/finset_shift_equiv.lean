module

public import Proofs.option_indexed_family
public import Proofs.independent_family_pair

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.finset_shift_equivalence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def shift_by_finset_add {D μ : Type} [DecidableEq μ] (S : Finset μ) (q : Option μ → ℕ) (v : ∀ i, vec_mod_q D (q i)) :
    ∀ i, vec_mod_q D (q i)
  | none => v none
  | some k => if k ∈ S then v (some k) + fun j => (((v none j).val : ℕ) : ZMod (q (some k))) else v (some k)

def shift_by_finset_sub {D μ : Type} [DecidableEq μ] (S : Finset μ) (q : Option μ → ℕ) (v : ∀ i, vec_mod_q D (q i)) :
    ∀ i, vec_mod_q D (q i)
  | none => v none
  | some k => if k ∈ S then v (some k) - fun j => (((v none j).val : ℕ) : ZMod (q (some k))) else v (some k)

def shift_by_finset_equiv (D : Type) {μ : Type} [DecidableEq μ] (S : Finset μ) (q : Option μ → ℕ) :
    (∀ i, vec_mod_q D (q i)) ≃ (∀ i, vec_mod_q D (q i)) where
  toFun := shift_by_finset_add S q
  invFun := shift_by_finset_sub S q
  left_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => by_cases hk : k ∈ S <;> simp [shift_by_finset_add, shift_by_finset_sub, hk]
  right_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => by_cases hk : k ∈ S <;> simp [shift_by_finset_add, shift_by_finset_sub, hk]

theorem reduction_modulus_product_bound (E : main_structure_spectral_character_approximation L) {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} (a : ν → bounded_measurable_function L)
    (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (hF : ∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q i))
    (hU : E.family_independence X) : conditional_lift_independence.independent_family_independent_family_triangular_decomposition Finset.univ fun i => E.ℛ.sieve_map_definition (a i) (q i) (X i) := by
  have := E.w.is_dense_field_ext
  obtain ⟨h_indep_subset, h_ae_linear⟩ := (indep_pi_iff (E := fun i => X i)).1 hU
  have hN : ∀ i, is_nonpositive_on_special_set (E.ℛ.sieve_map_definition (a i) (q i) (X i)) ∧ stabilizer_of_coloring (X i) (E.ℛ.sieve_map_definition (a i) (q i) (X i)) := fun i =>
    ⟨E.ℛ.apply_satisfies _ (option_indexed_families.energy_form_bound E (hF i)) (hF i).2.2.2.2 (h_indep_subset i),
      E.ℛ.fix _ (option_indexed_families.energy_form_bound E (hF i)) (hF i).2.2.2.2 (h_indep_subset i)⟩
  let Z : ν → product_finite_type → (Σ i, vec_mod_q E.w.D (q i)) := fun i ω => ⟨i, X i ω⟩
  have hfix : ∀ i, stabilizer_of_coloring (Z i) (E.ℛ.sieve_map_definition (a i) (q i) (X i)) := by
    intro i g hg
    apply (hN i).2 g
    funext ω
    have h1 := congrFun hg ω
    exact eq_of_heq (Sigma.mk.inj_iff.1 h1).2
  have h_bound_75 : mutually_independent fun i : (Finset.univ : Finset ν) => X i.1 := by
    refine ⟨fun i => h_ae_linear.1 i.1, fun cc => ?_⟩
    have h1 := h_ae_linear.2 (fun i => cc ⟨i, Finset.mem_univ i⟩)
    have e1 : (fun ω => ∀ α : (Finset.univ : Finset ν), X α.1 ω = cc α) =
        fun ω => ∀ i, X i ω = cc ⟨i, Finset.mem_univ i⟩ := by
      funext ω
      exact propext ⟨fun h i => h ⟨i, Finset.mem_univ i⟩, fun h α => h α.1⟩
    rw [e1, h1]
    exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun i => Finset.mem_univ i))
      (fun α => probability_x fun ω => X α.1 ω = cc α) _ (fun α => rfl)).symm
  have one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent fun i : (Finset.univ : Finset ν) => Z i :=
    additive_combinatorics_sieve.injective_map_composition h_bound_75 (fun α x => (⟨α.1, x⟩ : Σ i, vec_mod_q E.w.D (q i)))
  exact conditional_lift_independence.independent_family_measure_property one_point_weighted_sum_probabilistic_independence_bounds (fun i _ => ⟨(hN i).1, hfix i⟩)

end spectral_character_approximation.main_structure_spectral_character_approximation.finset_shift_equivalence

end
