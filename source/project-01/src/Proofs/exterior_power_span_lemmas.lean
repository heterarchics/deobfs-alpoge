import Proofs.vandermonde_exterior_wronskian

noncomputable section

open bounded_height_framework_2.V.extended_scheme_height_properties

namespace bounded_height_framework_2.main_multivariable_approximation.vandermonde_exterior_span

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (n : ℕ)

def mem_span_of_set_in_exterior_power (S : Set K) (w : ⋀[K]^n (Ω[K⁄k])) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin n → K), (∀ a, c a ∈ S) ∧ (∀ a i, z a i ∈ S) ∧
    w = ∑ a, c a • kaehler_differential_wedge k n (z a)

variable {k n} {O : ValuationSubring K}

theorem zero_mem_span_of_set : mem_span_of_set_in_exterior_power k n (O : Set K) 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, by simp⟩

theorem mem_span_of_set_in_exterior_power.add {w w' : ⋀[K]^n (Ω[K⁄k])} (h : mem_span_of_set_in_exterior_power k n (O : Set K) w)
    (h' : mem_span_of_set_in_exterior_power k n (O : Set K) w') : mem_span_of_set_in_exterior_power k n (O : Set K) (w + w') := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := h
  obtain ⟨t', c', z', hc', hz', rfl⟩ := h'
  refine ⟨t + t', Fin.append c c', Fin.append z z', fun a => ?_, fun a i => ?_, ?_⟩
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;> simp [hc, hc']
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;> simp [hz, hz']
  · simp [Fin.sum_univ_add]

theorem finset_sum_mem_span_of_set {ι : Type} (s : Finset ι) (f : ι → ⋀[K]^n (Ω[K⁄k]))
    (h : ∀ a ∈ s, mem_span_of_set_in_exterior_power k n (O : Set K) (f a)) : mem_span_of_set_in_exterior_power k n (O : Set K) (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_span_of_set
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))

theorem mem_span_of_set_in_exterior_power.smul {w : ⋀[K]^n (Ω[K⁄k])} {d : K} (hd : d ∈ O)
    (h : mem_span_of_set_in_exterior_power k n (O : Set K) w) :
    mem_span_of_set_in_exterior_power k n (O : Set K) (d • w) := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := h
  exact ⟨t, fun a => d * c a, z, fun a => mul_mem hd (hc a), hz,
    by simp [Finset.smul_sum, smul_smul]⟩

theorem decomposable_mem_span_of_set {z : Fin n → K} (hz : ∀ i, z i ∈ O) :
    mem_span_of_set_in_exterior_power k n (O : Set K) (kaehler_differential_wedge k n z) :=
  ⟨1, fun _ => 1, fun _ => z, fun _ => O.one_mem, fun _ => hz, by simp⟩

theorem smul_tprod_mem_span_of_set {m : ℕ} {w : ⋀[K]^n (Ω[K⁄k])} {d : K} (hd : d ∈ O)
    (h : mem_span_of_set_in_exterior_power k n (O : Set K) w) :
    is_expressible_over_set k n m (O : Set K)
      (d • PiTensorProduct.tprod K fun _ : Fin m => w : tensor_exterior_power k K n m) := by
  classical
  obtain ⟨t, c, z, hc, hz, rfl⟩ := h
  let e := Fintype.equivFin (Fin m → Fin t)
  refine ⟨Fintype.card (Fin m → Fin t), fun a => d * ∏ i, c (e.symm a i), fun a i => z (e.symm a i),
    fun a => mul_mem hd (prod_mem fun i _ => hc _), fun a i j => hz _ _, ?_⟩
  have hsum := (PiTensorProduct.tprod K).map_sum
    fun (_ : Fin m) (a : Fin t) => c a • kaehler_differential_wedge k n (z a)
  simp only [MultilinearMap.map_smul_univ] at hsum
  rw [hsum, Finset.smul_sum]
  simp only [smul_smul]
  exact (e.symm.sum_comp fun r => (d * ∏ i, c (r i)) •
    (PiTensorProduct.tprod K fun i => kaehler_differential_wedge k n (z (r i)) : tensor_exterior_power k K n m)).symm

end bounded_height_framework_2.main_multivariable_approximation.vandermonde_exterior_span
