import Proofs.galois_cocycle_matrices
import Proofs.adic_completion_expansion

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open Matrix
open frobenius_lift_framework (graded_structure)
variable {n l p m : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {a : matrix_inverse_data n m R} {x x' : R →+* A} {Y G G' : sq_matrix n A} {φ : A →+* A} {ψ : B →+* B}

theorem both {Q Q' : ∀ (_ : ℕ) {n l : ℕ}, graded_structure n l → (Fin l → ℤ) → algebraic_group_decomposition.lie_algebra_basis_structure l → Prop} (h : uniform_predicate_for_all_primes fun p _ _ H μ Λ _ => Q p H μ Λ)
    (h' : uniform_predicate_for_all_primes fun p _ _ H μ Λ _ => Q p H μ Λ → Q' p H μ Λ) : uniform_predicate_for_all_primes fun p _ _ H μ Λ _ => Q' p H μ Λ := fun n l H s =>
  let ⟨c, c0, a⟩ := h n l H s
  let ⟨c', _, b⟩ := h' n l H s
  ⟨c + c', by omega, fun Λ p μ hp e w => b Λ p μ hp (by omega) w (a Λ p μ hp (by omega) w)⟩
theorem ideal_relation_map {I : Ideal A} {J : Ideal B} (h : weight_decomposition_data H a I x x' Y) (τ : A →+* B) (e : I ≤ J.comap τ) :
    weight_decomposition_data H a J (τ.comp x) (τ.comp x') (Y.map τ) := by
  obtain ⟨h, q, q_bracket_bound, pm_identity⟩ := h
  refine ⟨fun f => map_sub τ _ _ ▸ e (h f), τ ∘ q, fun K => by simpa using congrArg τ (q_bracket_bound K), fun k => (pm_identity k).mono fun N c i j => ?_⟩
  have := Ideal.le_comap_pow τ k (Ideal.pow_right_mono e k (c i j))
  simpa [Matrix.sum_apply] using this
theorem computable_pred_nat_le_computable_function_closure_5 (τ : A →+* B) : Ideal.span {(p : A)} ≤ (Ideal.span {(p : B)}).comap τ :=
  (Ideal.span_singleton_le_iff_mem _).2 (by rw [Ideal.mem_comap, map_natCast]; exact Ideal.mem_span_singleton_self _)
theorem hasse_deriv_transport_ring_hom (h : is_eisenstein_conjugate p H a φ x G) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : is_eisenstein_conjugate p H a ψ (τ.comp x) (G.map τ) := by
  obtain ⟨Y, y, rfl⟩ := h
  exact ⟨_, by rw [← RingHom.comp_assoc, e]; exact ideal_relation_map y τ (computable_pred_nat_le_computable_function_closure_5 τ), Matrix.map_mul⟩
theorem hasse_deriv_transport_with_module {k : sq_matrix n A} (h : compatible_family_truncated_gauge_approximation p H μ Λ a φ G x k) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) :
    compatible_family_truncated_gauge_approximation p H μ Λ a ψ (G.map τ) (τ.comp x) (k.map τ) :=
  ⟨map_weight_support_and_adic_conditions_3 h.1 τ, quotient_ker_map_first h.2.1 τ, let ⟨_, b, c⟩ := h.2.2; ⟨_, hasse_deriv_transport_ring_hom b τ e, phi_galois_ring_map_compat c τ e⟩⟩
theorem prime_span_is_prime (hp : p.Prime) (o : 3 < p) (P : p_adic_complete_regular p A) : subspace_data_structure p (Ideal.span {(p : A)}) p := by
  have := P.2
  have m := Ideal.mem_span_singleton_self (p : A)
  obtain ⟨q, h⟩ := almost_complex_lattice_automorphic.weight_decomposition_data.prime_span_is_prime hp m (by omega)
  refine ⟨P.1, P.1, P.2, m, m, q, fun j => (h j).1, fun j => Ideal.mem_span_singleton.2 ((dvd_pow_self _ (by omega)).trans (h _).2),
    fun k => (Filter.eventually_ge_atTop (2 * k)).mono fun j e => ?_⟩
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact (pow_dvd_pow _ (by omega)).trans (h j).2
theorem property_P_preserved_under_ring_equiv {ι : Type} (e : B ≃+ (ι → A)) (P : p_adic_complete_regular p A) : p_adic_complete_regular p B := by
  have := P.2
  have s : ∀ (k : ℕ) b i, e ((k : B) * b) i = k * e b i := fun k b i => by rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul]
  have d : ∀ (k : ℕ) b b', b ≡ b' [SMOD (Ideal.span {(p : B)} ^ k • ⊤ : Submodule B B)] ↔
      ∀ i, e b i ≡ e b' i [SMOD (Ideal.span {(p : A)} ^ k • ⊤ : Submodule A A)] := fun k b b' => by
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← Nat.cast_pow,
      ← Pi.sub_apply, ← map_sub]
    refine ⟨fun ⟨c, h⟩ i => ⟨_, h ▸ s _ c i⟩, fun h => ?_⟩
    choose c h using h
    exact ⟨e.symm c, e.injective (funext fun i => by rw [s, h, e.apply_symm_apply])⟩
  have h1 : IsHausdorff (Ideal.span {(p : B)}) B := ⟨fun b h => e.injective (funext fun i =>
    IsHausdorff.eq_iff_smodEq.2 fun k => (d k _ _).1 (h k) i)⟩
  have h2 : IsPrecomplete (Ideal.span {(p : B)}) B := ⟨fun f h => by
    choose L hL using fun i => IsPrecomplete.prec (I := Ideal.span {(p : A)}) inferInstance (f := fun k => e (f k) i)
      fun c => (d _ _ _).1 (h c) i
    exact ⟨e.symm L, fun k => (d _ _ _).2 fun i => by rw [e.apply_symm_apply]; exact hL i k⟩⟩
  exact ⟨(Commute.isRegular_iff (Commute.all _)).2 fun b b' h => e.injective (funext fun i =>
    P.1.left ((s p b i).symm.trans ((congrArg (e · i) h).trans (s p b' i)))), ⟨⟩⟩
variable (p H μ Λ a) in
def hasse_deriv_uniqueness_and_properties : Prop := ∀ (A : Type) [CommRing A] (φ : A →+* A) x, p_adic_complete_regular p A → Lift p φ → (∃! G, is_eisenstein_conjugate p H a φ x G) ∧
  ∀ G, is_eisenstein_conjugate p H a φ x G → index_type_third_coproduct p H μ Λ G ∧ (∀ d : Derivation ℤ A A, derivation_compatibility_condition_p_adic_valuation_galois_2 H a a d x (φ.comp x) G) ∧
    ∀ x' G' Y, is_eisenstein_conjugate p H a φ x' G' → weight_decomposition_data H a (Ideal.span {(p : A)}) x x' Y → commutes_with_all_tovs φ G G' Y

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
