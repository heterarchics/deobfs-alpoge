module
public import Proofs.gaussian_theta_galois_equivariance

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations

private theorem injectivity_of_indexed_map {g M : ℕ} (hM : 0 < M) {k : ℕ}
    (hk : Nat.Coprime k M) : Function.Injective (cone_element_scalar_mult (g := g) hM k) := by
  intro c c' h
  simp only [cone_element_scalar_mult, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  refine Prod.ext h1 (funext fun j => Fin.ext ?_)
  have hj := congrArg (fun f => ((f j : Fin M) : ℕ)) h2
  simp only at hj
  have infimum_related_value : k * (c.2 j : ℕ) ≡ k * (c'.2 j : ℕ) [MOD M] := hj
  have hb := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hk) infimum_related_value
  unfold Nat.ModEq at hb
  rwa [Nat.mod_eq_of_lt (c.2 j).isLt, Nat.mod_eq_of_lt (c'.2 j).isLt] at hb

theorem equivariant_permutation_exists_gaussian_theta_transformations_3 : equivariant_permutation_exists_gaussian_theta_transformations_2 := by
  intro g M hM k hk
  have hfin : Finite (derivation_rank_kernel_structure g M) :=
    inferInstanceAs (Finite ((Fin g → Fin M) × (Fin g → Fin M)))
  exact ⟨Equiv.ofBijective _
    (Finite.injective_iff_bijective.mp (injectivity_of_indexed_map hM hk)), fun _ => rfl⟩

end bounded_height_framework_2.gaussian_theta_transformations
