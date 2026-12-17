module
public import Proofs.combined_field_map
public import Proofs.schanuel_span_adjoin
public import Proofs.adjoin_field_independence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.schanuel_main_existence_2
open MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding

variable (S : number_field_setup) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

theorem y_in_generated_set (j_invariant_like : Fin N × Fin (S.r + 1)) : y j_invariant_like ∈ gen (tree_eval θ lam y) :=
  IntermediateField.subset_adjoin _ _ ⟨some (.inr j_invariant_like), rfl⟩

theorem lam_in_set_C (ia : Fin p × Fin S.ω.g) : algebraMap S.E C (lam ia) ∈ gen (tree_eval θ lam y) :=
  IntermediateField.subset_adjoin _ _ ⟨some (.inl ia), rfl⟩

theorem k_in_generated_set (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (t : S.k) :
    algebraMap S.k C t ∈ gen (tree_eval θ lam y) := by
  have h_tsupport_subset_2 : algebraMap S.k C θ ∈ gen (tree_eval θ lam y) := IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have ht : t ∈ IntermediateField.adjoin ℚ {θ} := hθ ▸ IntermediateField.mem_top
  have is_unit_preserved_under_ring_map : (IntermediateField.adjoin ℚ {θ}).map (IsScalarTower.toAlgHom ℚ S.k C) ≤ gen (tree_eval θ lam y) := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    exact IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 h_tsupport_subset_2)
  exact is_unit_preserved_under_ring_map ⟨t, ht, rfl⟩

def lift_to_away_den (j : Fin N) (l : Fin (S.r + 1)) : gen (tree_eval θ lam y) := ⟨y (j, l), y_in_generated_set S θ lam y (j, l)⟩

def auxiliary_element (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (j : Fin N) (i : Fin p) (l : Fin (S.r + 1)) : C :=
  (n j : C)⁻¹ * ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m)) (S.ω.c a (o j) l)

theorem auxiliary_element_in_generated_subalgebra (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (j : Fin N) (i : Fin p) (l : Fin (S.r + 1)) : auxiliary_element S lam y n o j i l ∈ gen (tree_eval θ lam y) := by
  refine mul_mem (inv_mem (natCast_mem _ _)) (sum_mem fun a _ => mul_mem (lam_in_set_C S θ lam y _) ?_)
  exact jacobian_criterion_and_field_adjoin_construction.aeval_in_valuation_subring_mv_poly_coefficient_bounds (gen (tree_eval θ lam y)).toSubalgebra (k_in_generated_set S θ lam y hθ)
    (fun m => y_in_generated_set S θ lam y (j, m)) _

def coeff (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (j : Fin N)
    (i : Fin p) (l : Fin (S.r + 1)) : gen (tree_eval θ lam y) :=
  ⟨auxiliary_element S lam y n o j i l, auxiliary_element_in_generated_subalgebra S θ lam y hθ n o j i l⟩

def cross_product_symmetry (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (j₀ : Fin N) {d : ℕ}
    (shift_deriv : Basis (Fin d) (gen (tree_eval θ lam y)) (Derivation ℚ (gen (tree_eval θ lam y)) (gen (tree_eval θ lam y))))
    (J : Fin d → Fin p) : gen (tree_eval θ lam y) :=
  (Matrix.of fun i t => ∑ l, coeff S θ lam y hθ n o j₀ (J i) l * shift_deriv t (lift_to_away_den S θ lam y j₀ l)).det

end valuation_height_bounds_4.derivation_height_main.schanuel_main_existence_2
