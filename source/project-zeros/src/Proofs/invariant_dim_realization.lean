module

public import Proofs.rep_invariants_laplace
public import Proofs.irreducible_rep_list
public import Proofs.intertwining_invariants_dim
public import Proofs.pi_rep_invariant_subspace
public import Proofs.schur_dimension_formula
public import Proofs.invariant_rep_agreement

@[expose] public section

namespace spectral_character_approximation.representation_invariants

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem invariant_dim_well_defined {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (τ : Representation ℂ G W) :
    is_additive_invariant (G := G) (fun (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V) => Module.finrank ℂ (ρ.linHom τ).invariants) := by
  refine ⟨?_, ?_⟩
  · intro V V' _ _ _ _ _ _ ρ ρ' h
    obtain ⟨e⟩ := h
    exact invariants_dim_equiv_equal ρ ρ' τ e
  · intro V V' _ _ _ _ _ _ ρ σ
    exact invariants_dim_prod_additive ρ σ τ

open Classical in
theorem invariant_dim_realized {N : invariant_function_on_reps G} (hN : is_additive_invariant N) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (τ : Representation ℂ G W),
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V), N V ρ = Module.finrank ℂ (ρ.linHom τ).invariants := by
  obtain ⟨k, E, _, _, _, σ, hirr, hcov⟩ := existence_of_complete_irreducible_representation_list (G := G)
  obtain ⟨a, a_norm_sq⟩ : ∃ a : Fin k → ℕ, ∀ j, a j =
      if ∃ i < j, Nonempty ((σ i).Equiv (σ j)) then 0 else N (E j) (σ j) := ⟨_, fun _ => rfl⟩
  refine ⟨∀ j, Fin (a j) → E j, inferInstance, inferInstance, inferInstance,
    pi_representation fun j => pi_representation fun _ : Fin (a j) => σ j, ?_⟩
  intro V _ _ _ ρ
  refine invariant_agrees_on_irreps_implies_all hN (invariant_dim_well_defined _) ?_ ρ
  intro U _ _ _ π hπ
  show N U π = Module.finrank ℂ (π.linHom (pi_representation fun j => pi_representation fun _ : Fin (a j) => σ j)).invariants
  simp only [invariants_finrank_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨j₁, hj₁⟩ := hcov U π hπ
  set S : Finset (Fin k) := Finset.univ.filter fun j => Nonempty (π.Equiv (σ j)) with hS
  have nonempty_set : S.Nonempty := ⟨j₁, by simp [S, hj₁]⟩
  obtain ⟨j₀, h_pow_le_j, sep_poly_cond⟩ : ∃ j₀ ∈ S, ∀ j ∈ S, j₀ ≤ j :=
    ⟨S.min' nonempty_set, S.min'_mem nonempty_set, fun j hj => S.min'_le j hj⟩
  have sieve_bound : Nonempty (π.Equiv (σ j₀)) := by simpa [S] using h_pow_le_j
  have exists_orthogonal_nilpotent_element : ∀ j, Nonempty (π.Equiv (σ j)) → j₀ ≤ j := fun j hj => sep_poly_cond j (by simp [S, hj])
  obtain ⟨f₀⟩ := sieve_bound
  have ha₀ : a j₀ = N (E j₀) (σ j₀) := by
    rw [a_norm_sq, if_neg]
    rintro ⟨i, hi, ⟨e⟩⟩
    exact absurd (exists_orthogonal_nilpotent_element i ⟨f₀.trans e.symm⟩) (not_le.mpr hi)
  have ha : ∀ j, j ≠ j₀ → Nonempty (π.Equiv (σ j)) → a j = 0 := by
    intro j kernel_nonzero_2 hn
    obtain ⟨f⟩ := hn
    have hlt : j₀ < j := lt_of_le_of_ne (exists_orthogonal_nilpotent_element j ⟨f⟩) (Ne.symm kernel_nonzero_2)
    rw [a_norm_sq, if_pos ⟨j₀, hlt, ⟨f₀.symm.trans f⟩⟩]
  have key : ∀ j, a j * Module.finrank ℂ (π.linHom (σ j)).invariants =
      if j = j₀ then N (E j₀) (σ j₀) else 0 := by
    intro j
    rw [schur_dimension_formula π (σ j) hπ (hirr j)]
    by_cases j_eq_j_prime : j = j₀
    · subst j_eq_j_prime
      rw [if_pos ⟨f₀⟩, if_pos rfl, ha₀, mul_one]
    · rw [if_neg j_eq_j_prime]
      by_cases hn : Nonempty (π.Equiv (σ j))
      · rw [ha j j_eq_j_prime hn, zero_mul]
      · rw [if_neg hn, mul_zero]
  rw [Finset.sum_congr rfl fun j _ => key j]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact hN.1 U (E j₀) π (σ j₀) ⟨f₀⟩

end

end spectral_character_approximation.representation_invariants
