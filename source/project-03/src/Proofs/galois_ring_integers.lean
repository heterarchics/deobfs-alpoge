import Proofs.galois_stabilizer_p_adic

namespace kz_exponential_property.galois_ring_of_integers

open NumberField IntermediateField galois_stabilizer_arithmetic
section
variable (k : Type) [Field k] [NumberField k] [Algebra k algebraic_closure_Q_galois_stabilizer_arithmetic]

theorem is_galois_extension_galois_ring_of_integers : IsGalois k algebraic_closure_Q_galois_stabilizer_arithmetic := by
  have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
  have : IsAlgClosure k algebraic_closure_Q_galois_stabilizer_arithmetic := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩
  exact IsAlgClosure.isGalois k algebraic_closure_Q_galois_stabilizer_arithmetic

instance : SMulCommClass (algebraic_closure_Q_galois_stabilizer_arithmetic ≃ₐ[k] algebraic_closure_Q_galois_stabilizer_arithmetic) (𝓞 k) (𝓞 algebraic_closure_Q_galois_stabilizer_arithmetic) := ⟨fun g a x => RingOfIntegers.ext (by
  rw [Algebra.smul_def, Algebra.smul_def]
  change g (algebraMap k algebraic_closure_Q_galois_stabilizer_arithmetic a * x) = algebraMap k algebraic_closure_Q_galois_stabilizer_arithmetic a * g x
  rw [map_mul, g.commutes])⟩

theorem invariant : Algebra.IsInvariant (𝓞 k) (𝓞 algebraic_closure_Q_galois_stabilizer_arithmetic) (algebraic_closure_Q_galois_stabilizer_arithmetic ≃ₐ[k] algebraic_closure_Q_galois_stabilizer_arithmetic) := ⟨fun x hx => by
  have := is_galois_extension_galois_ring_of_integers k
  have h1 : (x : algebraic_closure_Q_galois_stabilizer_arithmetic) ∈ (⊥ : IntermediateField k algebraic_closure_Q_galois_stabilizer_arithmetic) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, mem_fixedField_iff]
    exact fun g _ => congrArg Subtype.val (hx g)
  obtain ⟨q, hq⟩ := mem_bot.1 h1
  have h2 : IsIntegral ℤ q :=
    (isIntegral_algHom_iff (algebraMap k algebraic_closure_Q_galois_stabilizer_arithmetic).toIntAlgHom (algebraMap k algebraic_closure_Q_galois_stabilizer_arithmetic).injective).1
      (hq ▸ x.isIntegral_coe : IsIntegral ℤ (algebraMap k algebraic_closure_Q_galois_stabilizer_arithmetic q))
  exact ⟨⟨q, h2⟩, RingOfIntegers.ext hq⟩⟩

theorem exists_equiv_of_measurable (P Q : Ideal (𝓞 algebraic_closure_Q_galois_stabilizer_arithmetic)) [P.IsPrime] [Q.IsPrime]
    (h : P.under (𝓞 k) = Q.under (𝓞 k)) :
    ∃ g : algebraic_closure_Q_galois_stabilizer_arithmetic ≃ₐ[k] algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ x : 𝓞 algebraic_closure_Q_galois_stabilizer_arithmetic, x ∈ Q ↔ g • x ∈ P := by
  have := is_galois_extension_galois_ring_of_integers k
  have := invariant k
  let _ : TopologicalSpace (𝓞 algebraic_closure_Q_galois_stabilizer_arithmetic) := ⊥
  have : DiscreteTopology (𝓞 algebraic_closure_Q_galois_stabilizer_arithmetic) := ⟨rfl⟩
  have : ContinuousSMul (algebraic_closure_Q_galois_stabilizer_arithmetic ≃ₐ[k] algebraic_closure_Q_galois_stabilizer_arithmetic) (𝓞 algebraic_closure_Q_galois_stabilizer_arithmetic) := continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := k) (x : algebraic_closure_Q_galois_stabilizer_arithmetic) using 2
    ext g
    exact RingOfIntegers.ext_iff
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := algebraic_closure_Q_galois_stabilizer_arithmetic ≃ₐ[k] algebraic_closure_Q_galois_stabilizer_arithmetic) P Q h
  exact ⟨g⁻¹, fun x => by rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]⟩

variable {p : ℕ} [hp : Fact p.Prime] (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p)
end

variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime] {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p} {e' : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p'}
end kz_exponential_property.galois_ring_of_integers
