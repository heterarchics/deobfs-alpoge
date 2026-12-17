import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Proofs.padic_norm_integral_element
import Proofs.finite_aut_orbit_range
import Proofs.valuation_subring_surjective
import Proofs.hilbert_degree_inequality
import Proofs.lift_exponential_property
import Proofs.theta_kernel_existence
import Proofs.arith_godel_encoding
import Proofs.computable_function_closure

namespace galois_stabilizer_arithmetic.prime_ideal_containment_set

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem computable_choice {r : α → β → Prop} (hr : ComputablePred fun x : α × β => r x.1 x.2)
    (h : ∀ a, ∃ b, r a b) : ∃ f : α → β, Computable f ∧ ∀ a, r a (f a) := by
  classical
  let P : α → ℕ → Prop := fun a n => ∃ b ∈ (Encodable.decode n : Option β).toList, r a b
  have hP : ComputablePred fun x : α × ℕ => P x.1 x.2 :=
    computable_pred_exists_mem_list_computable_function_closure_5 (r := fun (x : α × ℕ) b => r x.1 b) (computable_pred_comp_computable_function_closure_5 hr (g := fun y : (α × ℕ) × β => (y.1.1, y.2))
      (by fun_prop))
      (Primrec.optionToList.to_comp.comp (Computable.decode.comp Computable.snd))
  have ex : ∀ a, ∃ n, P a n := fun a => by
    obtain ⟨b, hb⟩ := h a
    exact ⟨Encodable.encode b, b, by simp, hb⟩
  choose f h1 h2 using fun a => Nat.find_spec (ex a)
  refine ⟨f, Computable.option_some_iff.1
    ((Computable.decode.comp (Computable.find hP ex)).of_eq fun a => ?_), h2⟩
  simpa using h1 a

class computable_ring [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] : Prop where
  add : Computable₂ fun a b : algebraic_closure_Q_galois_stabilizer_arithmetic => a + b
  mul : Computable₂ fun a b : algebraic_closure_Q_galois_stabilizer_arithmetic => a * b

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic]

structure _root_.galois_stabilizer_arithmetic.computable_ring_with_prime_decomposition (e : valuation_transfer_main) : Prop where
  add : Computable₂ fun a b : algebraic_closure_Q_galois_stabilizer_arithmetic => a + b
  mul : Computable₂ fun a b : algebraic_closure_Q_galois_stabilizer_arithmetic => a * b
  sat : ComputablePred fun x : (ℕ × ℕ) × List algebraic_closure_Q_galois_stabilizer_arithmetic => ∃ (_ : Fact x.1.1.Prime) (φ : arith_formula),
    φ.arith_term_encode = x.1.2 ∧ φ.truncation_cone_approximation x.1.1 fun i => e x.1.1 (x.2.getD i 0)

theorem _root_.galois_stabilizer_arithmetic.computable_ring_with_prime_decomposition.computable_ring_of_prime_decomp {e : valuation_transfer_main} (he : computable_ring_with_prime_decomposition e) : computable_ring := ⟨he.add, he.mul⟩

variable [computable_ring] {f g : α → algebraic_closure_Q_galois_stabilizer_arithmetic}

@[fun_prop] theorem computable_add_computable_function_closure_2_3 (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  computable_ring.add.comp hf hg

@[fun_prop] theorem computable_mul_computable_function_closure_2_3 (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  computable_ring.mul.comp hf hg

@[fun_prop] theorem computable_inv_computable_function_closure_2 (hf : Computable f) : Computable fun a => (f a)⁻¹ := by
  obtain ⟨i, h1, h2⟩ := computable_choice (r := fun a b : algebraic_closure_Q_galois_stabilizer_arithmetic => a * b = 1 ∨ a = 0 ∧ b = 0)
    (computable_pred_or_computable_function_closure_5 (computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop))
      (computable_pred_and_computable_function_closure_5 (computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop)) (computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop))))
    fun a => ⟨a⁻¹, by by_cases h : a = 0 <;> simp [h]⟩
  refine (h1.comp hf).of_eq fun a => ?_
  rcases h2 (f a) with h | h
  · exact eq_inv_of_mul_eq_one_right h
  · rw [h.2, h.1, inv_zero]

@[fun_prop] theorem computable_pow_computable_function_closure_2_3 (hf : Computable f) {n : α → ℕ} (hn : Computable n) :
    Computable fun a => f a ^ n a :=
  (iterate (h := fun a x => f a * x) (by fun_prop) hn (const 1)).of_eq fun a => by simp

@[fun_prop] theorem computable_list_sum_computable_function_closure_2 {l : α → List algebraic_closure_Q_galois_stabilizer_arithmetic} (hl : Computable l) : Computable fun a => (l a).sum :=
  (foldr hl (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction l a <;> simp [*]

end galois_stabilizer_arithmetic.prime_ideal_containment_set
