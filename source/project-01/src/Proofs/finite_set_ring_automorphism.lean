import Proofs.galois_stabilizer_arithmetic_2

namespace galois_stabilizer_arithmetic.main_structure_unitary_approximation_setup

variable {l : ℕ} [hl : Fact l.Prime] (τ : ℤ√2 →+* PadicAlgCl l)
variable {τ}
variable {k : field_structure_def}

theorem submodule_integer_basis_existence (M : field_structure_def) [NumberField M] :
    ∃ S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, (∀ a ∈ S, g a = a) → g ∈ stabilizer_of_intermediate_field M := by
  classical
  let b := Module.finBasis ℚ M
  refine ⟨Finset.univ.image fun i => (b i : algebraic_closure_Q_galois_stabilizer_arithmetic), fun g hg z hz => ?_⟩
  have e : z = ∑ i, (b.repr ⟨z, hz⟩ i : algebraic_closure_Q_galois_stabilizer_arithmetic) * (b i : algebraic_closure_Q_galois_stabilizer_arithmetic) := by
    have := congrArg (algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic) (b.sum_repr ⟨z, hz⟩)
    rw [map_sum] at this
    refine this.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Rat.smul_def, map_mul, map_ratCast]; rfl
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_ratCast, hg _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))]

end galois_stabilizer_arithmetic.main_structure_unitary_approximation_setup
