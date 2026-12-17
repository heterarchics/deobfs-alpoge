module
public import Proofs.matroid_field_bridge
public import Proofs.matrix_image_galois_connection
public import Proofs.shift_monotone_convexity

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.field_bridge_data
open entropy_decomposition_determinant
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem matrix_entry_divisibility_bound {c : O} (hc : c ≠ 0) {t t' : Matrix κ ι O} (h : ∀ k i, c ∣ t k i - t' k i)
    {Y : B.T.Sub ι} (hY : Y ∈ B.T.C ι) (y_in_orbit : Y ≤ B.T.o.pow ι) :
    B.graph_is_open t Y ≤ B.graph_is_open t' Y ⊔ B.T.nat_poly_bound_growth_bound_predicates (B.val c) (B.T.o.pow κ) := by
  classical
  choose r hr using h
  have ht : t = t' + (c • (1 : Matrix κ κ O)) * Matrix.of r := by
    ext k i
    have := hr k i
    simp only [Matrix.add_apply, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
    linear_combination this
  have h_div_mul_cancel : B.graph_is_open (Matrix.of r) Y ∈ B.T.C κ := B.field_bridge (Matrix.of r) Y hY
  have hro : B.graph_is_open (Matrix.of r) Y ≤ B.T.o.pow κ :=
    ((B.matrix_image_preimage_galois (Matrix.of r)).monotone_l y_in_orbit).trans (B.matrix_property_2 (Matrix.of r))
  have h_submodule_pow_le : B.graph_is_open ((c • (1 : Matrix κ κ O)) * Matrix.of r) Y =
      B.T.nat_poly_bound_growth_bound_predicates (B.val c) (B.graph_is_open (Matrix.of r) Y) := by
    rw [← B.op_inverse_composition]
    exact B.scalar c hc _ h_div_mul_cancel
  rw [ht]
  refine (B.matrix_sum_image_subadditive _ _ Y).trans (sup_le_sup_left ?_ _)
  rw [h_submodule_pow_le]
  exact (entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff (T := B.T) _ h_div_mul_cancel entropy_decomposition_determinant.ring_like_structure_on_relation.pow_in_class).2 hro

end additive_combinatorics_sieve.Field.field_bridge_data
