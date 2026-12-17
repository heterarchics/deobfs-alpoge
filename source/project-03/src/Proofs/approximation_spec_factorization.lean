import Proofs.galois_stabilizer_p_adic
import Proofs.padic_norm_bounds_2
import Proofs.integral_element_norm

namespace galois_stabilizer_arithmetic.approximation_spec_factorization

open Filter padic_norm_roots_of_unity Algebra.TensorProduct
open scoped TensorProduct

def eventually_all_primes (Φ : ∀ (p : ℕ) [Fact p.Prime], (algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) → Prop) : Prop :=
  ∀ᶠ m in atTop, ∀ (p : ℕ) [Fact p.Prime], m < p → ∀ e, Φ p e

variable {Φ Ψ : ∀ (p : ℕ) [Fact p.Prime], (algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) → Prop}

theorem eventually_all_primes.mono (h : eventually_all_primes Φ) (k : ∀ p [Fact p.Prime] e, Φ p e → Ψ p e) : eventually_all_primes Ψ :=
  Eventually.mono h fun _ h p _ hp e => k p e (h p hp e)

theorem eventually_all_primes.ramsey_and (h : eventually_all_primes Φ) (k : eventually_all_primes Ψ) : eventually_all_primes fun p _ e => Φ p e ∧ Ψ p e :=
  (Eventually.and h k).mono fun _ h p _ hp e => ⟨h.1 p hp e, h.2 p hp e⟩

theorem eventually_all_primes.of_fintype_sum (k : ∀ p [Fact p.Prime] e, Ψ p e) : eventually_all_primes Ψ := .of_forall fun _ p _ _ e => k p e

theorem eventually_all_primes.all {J : Type} [Finite J] {Φ : J → ∀ (p : ℕ) [Fact p.Prime], (algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) → Prop}
    (h : ∀ j, eventually_all_primes (Φ j)) : eventually_all_primes fun p _ e => ∀ j, Φ j p e :=
  (eventually_all.2 h).mono fun _ h p _ hp e j => h j p hp e

variable {M : intermediate_field_Q_galois_stabilizer_arithmetic} [NumberField M]

theorem integral_element_norm_le_one_approximation_spec_factorization (z : M) : eventually_all_primes fun _ _ e => ‖e (algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic z)‖ ≤ 1 :=
  (ideal_theory_prime.number_field_embedding_norm_bounded z).mono fun _ h p _ hp e => h p hp (e.comp (algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic))

variable {R : Type} [CommRing R] [Algebra M R] {n : ℕ} (x : Fin n → R)

structure approx_pair_approximation_spec_factorization {p : ℕ} [Fact p.Prime] (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) (r : ℝ) (w w' : R →ₐ[M] algebraic_closure_Q_galois_stabilizer_arithmetic) :
    Prop where
  left : ∀ l, ‖e (w (x l))‖ ≤ 1
  right : ∀ l, ‖e (w' (x l))‖ ≤ 1
  sub : ∀ l, ‖e (w (x l)) - e (w' (x l))‖ ≤ r

section
variable {x} {p : ℕ} [Fact p.Prime] {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p} {r : ℝ} {w w' w'' : R →ₐ[M] algebraic_closure_Q_galois_stabilizer_arithmetic}

omit [NumberField M] in
theorem approx_pair_approximation_spec_factorization.symm (h : approx_pair_approximation_spec_factorization x e r w w') : approx_pair_approximation_spec_factorization x e r w' w :=
  ⟨h.right, h.left, fun l => (norm_sub_rev _ _).trans_le (h.sub l)⟩

omit [NumberField M] in
theorem approx_pair_approximation_spec_factorization.trans (h : approx_pair_approximation_spec_factorization x e r w w') (k : approx_pair_approximation_spec_factorization x e r w' w'') : approx_pair_approximation_spec_factorization x e r w w'' :=
  ⟨h.left, k.right, fun l => by simpa using norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.sub l) (k.sub l)⟩

omit [NumberField M] in
theorem approx_pair_approximation_spec_factorization.Le_refl (h : approx_pair_approximation_spec_factorization x e r w w') (hr : 0 ≤ r) : approx_pair_approximation_spec_factorization x e r w w :=
  ⟨h.left, h.left, fun l => by simpa using hr⟩

theorem mul_le' {a b : PadicAlgCl p} {s t : ℝ} (h : ‖a‖ ≤ s) (k : ‖b‖ ≤ t) : ‖a * b‖ ≤ s * t :=
  (norm_mul _ _).trans_le (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))

theorem norm_mul_approx {a a' b b' : PadicAlgCl p} (h1 : ‖a‖ ≤ 1) (h2 : ‖b'‖ ≤ 1) (h3 : ‖a - a'‖ ≤ r)
    (h4 : ‖b - b'‖ ≤ r) : ‖a * b - a' * b'‖ ≤ r := by
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by ring]
  exact norm_add_le_of_le_padic_norm_bounds_and_embeddings (by simpa using mul_le' h1 h4) (by simpa using mul_le' h3 h2)

end

theorem realized_L_lipschitz (hx : Algebra.adjoin M (Set.range x) = ⊤) (a : R) : eventually_all_primes fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ w w' : R →ₐ[M] algebraic_closure_Q_galois_stabilizer_arithmetic, approx_pair_approximation_spec_factorization x e r w w' →
      ‖e (w a)‖ ≤ 1 ∧ ‖e (w a) - e (w' a)‖ ≤ r := by
  have ha : a ∈ Algebra.adjoin M (Set.range x) := hx ▸ trivial
  induction ha using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨l, rfl⟩ := h
    exact .of_fintype_sum fun _ _ _ _ _ _ _ h => ⟨h.left l, h.sub l⟩
  | algebraMap c =>
    exact (integral_element_norm_le_one_approximation_spec_factorization c).mono fun _ _ _ h r hr w w' _ => by simpa [hr] using h
  | add a b _ _ ha hb =>
    refine (ha.ramsey_and hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_add]
    exact ⟨norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.1 r hr w w' k).1 (h.2 r hr w w' k).1, by
      rw [add_sub_add_comm]
      exact norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.1 r hr w w' k).2 (h.2 r hr w w' k).2⟩
  | mul a b _ _ ha hb =>
    refine (ha.ramsey_and hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_mul]
    exact ⟨by simpa using mul_le' (h.1 r hr w w' k).1 (h.2 r hr w w' k).1,
      norm_mul_approx (h.1 r hr w w' k).1 (h.2 r hr w' w k.symm).1 (h.1 r hr w w' k).2
        (h.2 r hr w w' k).2⟩

theorem tensor_approx_bound (hx : Algebra.adjoin M (Set.range x) = ⊤) (s : R ⊗[M] R) : eventually_all_primes fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ u u' w w' : R →ₐ[M] algebraic_closure_Q_galois_stabilizer_arithmetic, approx_pair_approximation_spec_factorization x e r u u' → approx_pair_approximation_spec_factorization x e r w w' →
      ‖e (productMap u w s)‖ ≤ 1 ∧ ‖e (productMap u w s) - e (productMap u' w' s)‖ ≤ r ∧
      ‖e (productMap u w s) - e (productMap u' w s) -
        (e (productMap u w' s) - e (productMap u' w' s))‖ ≤ r * r := by
  induction s using TensorProduct.induction_on with
  | zero => exact .of_fintype_sum fun _ _ _ r hr _ _ _ _ _ _ => by simp [hr, mul_nonneg]
  | tmul a b =>
    refine ((realized_L_lipschitz x hx a).ramsey_and (realized_L_lipschitz x hx b)).mono fun _ _ e h r hr u u' w w' k k' => ?_
    simp only [productMap_apply_tmul, map_mul]
    refine ⟨by simpa using mul_le' (h.1 r hr _ _ k).1 (h.2 r hr _ _ k').1,
      norm_mul_approx (h.1 r hr _ _ k).1 (h.2 r hr _ _ k'.symm).1 (h.1 r hr _ _ k).2
        (h.2 r hr _ _ k').2, ?_⟩
    convert mul_le' (h.1 r hr _ _ k).2 (h.2 r hr _ _ k').2 using 2
    ring
  | add a b ha hb =>
    refine (ha.ramsey_and hb).mono fun _ _ _ h r hr u u' w w' k k' => ?_
    obtain ⟨a1, a2, a3⟩ := h.1 r hr _ _ _ _ k k'
    obtain ⟨exponential_size_bound, product_le_exponential, card_le_two_pow_threshold⟩ := h.2 r hr _ _ _ _ k k'
    simp only [map_add]
    refine ⟨norm_add_le_of_le_padic_norm_bounds_and_embeddings a1 exponential_size_bound, ?_, ?_⟩
    · convert norm_add_le_of_le_padic_norm_bounds_and_embeddings a2 product_le_exponential using 2
      ring
    · convert norm_add_le_of_le_padic_norm_bounds_and_embeddings a3 card_le_two_pow_threshold using 2
      ring

end galois_stabilizer_arithmetic.approximation_spec_factorization
