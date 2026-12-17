module

public import Proofs.bounded_height_diophantine

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

private lemma sum_reindex_erase {K : Type} [AddCommMonoid K] {r : ℕ} (I : Finset (Fin r))
    (j₀ : Fin r) (g : Fin r → K) :
    ∑ i, g ((I.erase j₀).equivFin.symm i) = ∑ j ∈ I.erase j₀, g j := by
  rw [Equiv.sum_comp (I.erase j₀).equivFin.symm (fun s => g s)]
  exact Finset.sum_coe_sort _ g

theorem module_instance_2 : bounded_finite_constrained_finite_implication := by
  intro h_inverse h_transcendence_basis_finite K _ _ T r a I j₀ sieve_bound
  classical
  by_cases ha : a j₀ = 0
  · refine Set.finite_empty.subset ?_
    rintro x ⟨-, -, -, exists_orthogonal_nilpotent_element⟩
    exact exists_orthogonal_nilpotent_element.2.1 j₀ sieve_bound (by simp [ha])
  let e : Fin (I.erase j₀).card ≃ {j // j ∈ I.erase j₀} := (I.erase j₀).equivFin.symm
  let a' : Fin (I.erase j₀).card → K := fun i => -a (e i) / a j₀
  obtain ⟨A, hA⟩ := h_inverse (I.erase j₀).card (Module.finrank ℚ K)
  let C : ℝ := A * (1 + height_with_unity_prepended a' + Real.log |(discr K : ℝ)| + Real.log (product_abs_norms_finite_places T))
  let f : (Fin r → K) → (Fin (I.erase j₀).card → K) := fun x i => x (e i)
  have h_mem_iff_mul_eq_zero : ∀ i, ((e i : {j // j ∈ I.erase j₀}) : Fin r) ∈ I :=
    fun i => Finset.mem_of_mem_erase (e i).2
  refine Set.Finite.of_finite_image (f := f) ((h_transcendence_basis_finite K _ C).subset ?_) ?_
  · rintro _ ⟨x, ⟨hx0, -, hxu, exists_orthogonal_nilpotent_element⟩, rfl⟩
    have h_sum_bound_11 : ∑ j ∈ I.erase j₀, a j * x j = -a j₀ := by
      have h := exists_orthogonal_nilpotent_element.2.2.1
      simp only at h
      rw [← Finset.add_sum_erase I _ sieve_bound, hx0, mul_one] at h
      linear_combination h
    have homogeneous_scaling_identity : ∀ J : Finset (Fin (I.erase j₀).card),
        ∑ i ∈ J, a' i * f x i = -(a j₀)⁻¹ * ∑ i ∈ J, a (e i) * x (e i) := by
      intro J
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [a', f]
      ring
    refine hA K rfl T a' (f x) (fun i => hxu _ (h_mem_iff_mul_eq_zero i)) ?_ ?_
    · rw [homogeneous_scaling_identity,
        sum_reindex_erase I j₀ (fun j => a j * x j), h_sum_bound_11, neg_mul_neg, inv_mul_cancel₀ ha]
    · intro J left_kernel_of_one_minus_eps h
      let emb : Fin (I.erase j₀).card ↪ Fin r :=
        e.toEmbedding.trans (Function.Embedding.subtype _)
      have h_indep_subset : J.map emb ⊂ I := by
        refine (Finset.ssubset_iff_of_subset ?_).2 ⟨j₀, sieve_bound, ?_⟩
        · intro j hj
          obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
          exact h_mem_iff_mul_eq_zero i
        · intro hj
          obtain ⟨i, -, hi⟩ := Finset.mem_map.1 hj
          exact Finset.ne_of_mem_erase (e i).2 hi
      have kernel_nonzero := exists_orthogonal_nilpotent_element.2.2.2 _ h_indep_subset (left_kernel_of_one_minus_eps.map)
      rw [Finset.sum_map] at kernel_nonzero
      rw [homogeneous_scaling_identity] at h
      exact kernel_nonzero ((mul_eq_zero.1 h).resolve_left (by simpa using ha))
  · rintro x ⟨hx0, hx1, -, -⟩ y ⟨hy0, hy1, -, -⟩ hxy
    funext j
    by_cases radical_mem : j ∈ I
    · by_cases hj : j = j₀
      · rw [hj, hx0, hy0]
      · have hm : j ∈ I.erase j₀ := Finset.mem_erase.2 ⟨hj, radical_mem⟩
        have := congrFun hxy (e.symm ⟨j, hm⟩)
        simpa [f] using this
    · rw [hx1 j radical_mem, hy1 j radical_mem]

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
