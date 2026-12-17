import Proofs.height_bound_nullstellensatz
import Proofs.monomial_degree_finsupp_lemmas
import Proofs.poly_height_bounds_2
import Proofs.degree_bound_specialization
set_option autoImplicit false

namespace parametrization_bound_main_framework.M.P
end parametrization_bound_main_framework.M.P
namespace effective_nullstellensatz_2.M.P
open parametrization_bound_main_framework parametrization_bound_main_framework.M.P
variable [height_bound_class]
open MvPolynomial IntermediateField reduction_valuation_roth transcendence_bounded_freeness hilbert_function_degree_bounds bounded_height_framework_2.V.primcodable_structure hilbert_function_degree_bounds.B.Z effective_nullstellensatz_2.M.K
open hilbert_function_degree_bounds.C (main_result_6_2)
noncomputable section
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness
variable {K L F R A τ τ' : Type} [Field K] [Field L] [Field F] [CommRing R] [CommRing A] {N d g : ℕ}

def symmetric_poly_homogeneous (u : bounded_poly_property (N + 1) d → R) : tangent_space_structure N R := ∑ μ : bounded_poly_property (N + 1) d with ∑ i, (μ i : ℕ) = d, monomial (to_finsupp_monomial_lemmas μ).tail (u μ)
theorem symmetric_poly_homogeneous_eval_eq (u : bounded_poly_property (N + 1) d → K) : polynomial_hom_add_variable (main_result_6_2 u) = symmetric_poly_homogeneous u := eval_monomial_tail_monomial_lemmas u
theorem symmetric_poly_map_commutes (φ : R →+* A) (u : bounded_poly_property (N + 1) d → R) : MvPolynomial.map φ (symmetric_poly_homogeneous u) = symmetric_poly_homogeneous (φ ∘ u) := by
  simp only [symmetric_poly_homogeneous, map_sum, map_monomial, Function.comp]
theorem symmetric_poly_coeff_extract (u : bounded_poly_property (N + 1) d → R) {μ : bounded_poly_property (N + 1) d} (e : ∑ i, (μ i : ℕ) = d) : (symmetric_poly_homogeneous u).coeff (to_finsupp_monomial_lemmas μ).tail = u μ :=
  coeff_monomial_sum_at_inj_point _ (fun μ : bounded_poly_property (N + 1) d => (to_finsupp_monomial_lemmas μ).tail) u tail_map_inj_on_degree_d (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩)
theorem aeval_eq_eval_algebra_map_symmetric_polynomials [Algebra R A] (u : bounded_poly_property (N + 1) d → R) (w : Fin (N + 1) → A) : aeval w (symmetric_poly_homogeneous u) = eval w (symmetric_poly_homogeneous (algebraMap R A ∘ u)) := by
  rw [← symmetric_poly_map_commutes, eval_map, aeval_def]
def up (a : bounded_poly_property (N + 1) d → τ) (b : Fin (N + 1) → τ) : MvPolynomial τ ℤ :=
  ∑ μ : bounded_poly_property (N + 1) d with ∑ i, (μ i : ℕ) = d, X (a μ) * ∏ i, X (b i) ^ (μ i.succ : ℕ)
theorem up_aeval_eq_eval (v : τ → A) (a : bounded_poly_property (N + 1) d → τ) (b : Fin (N + 1) → τ) : aeval v (up a b) = eval (v ∘ b) (symmetric_poly_homogeneous (v ∘ a)) := by
  simp only [up, symmetric_poly_homogeneous, map_sum, eval_monomial, map_mul, map_prod, map_pow, aeval_X]
  exact Finset.sum_congr rfl fun μ _ => by rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _]; rfl
theorem up_degree_bound_symmetric_polynomials (a : bounded_poly_property (N + 1) d → τ) (b : Fin (N + 1) → τ) (h : N ≤ g) (h' : d ≤ g) : bounded_height_number_field_conditions (T 5 g) (up a b) := by
  refine monotone_in_degree_log_derivative_valuation_pairs_2 ((trace_ball τ _ _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun μ _ => height_of_mul (height_of_variable_algebraic_adjoin_dependence _) ((trace_ball τ _ d 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun i _ =>
    monotone_in_degree_log_derivative_valuation_pairs_2 ((trace_ball τ τ 1 0 _ 0).2.2.2.2.2.2.2.1 (height_of_variable_algebraic_adjoin_dependence (b i)) _) ((mul_one _).trans_le (μ i.succ).is_le)).2).1 ?_
  have x : ∀ {j a}, a ≤ g → Le j (T 0 g) a := fun l => .le_of_le_R (l.trans (shifted_iterate_le_self 0 g))
  refine T_inequality_via_sum_indices 4 0 (.add (.add .le_of_le_default (.mul (.Le_antitone (Finset.card_fin _).le (.add (x h) .le_of_le_default)) (x h'))) (.Le_antitone ((Finset.card_filter_le _ _).trans_eq ?_)
    (.pow (b := N + 2) (.add (x h') (b := 1) .le_of_le_default) (.add (x h) .le_of_le_default))))
  simp
theorem isomorphic_extension_criterion {v : τ → L} {v' : τ → F} (h : zero_preserving_map v v') {x : τ' → L} {x' : τ' → F} (q : ∀ i, ∃ p q : MvPolynomial τ ℤ,
    aeval v' q ≠ 0 ∧ aeval v q * x i = aeval v p ∧ aeval v' q * x' i = aeval v' p) : zero_preserving_map x x' := fun f e => by
  obtain ⟨p, q, n, a, b⟩ : ∃ p q : MvPolynomial τ ℤ, aeval v' q ≠ 0 ∧ aeval v q * aeval x f = aeval v p ∧ aeval v' q * aeval x' f = aeval v' p := by
    clear e
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨C a, 1, by simp, by simp, by simp⟩
    | add f f' a b =>
      obtain ⟨p, q, n, a1, a2⟩ := a
      obtain ⟨p', q', n', box_power, box_scalar_multiple⟩ := b
      exact ⟨p * q' + p' * q, q * q', by simp [n, n'], by simp only [map_add, map_mul, ← a1, ← box_power]; ring,
        by simp only [map_add, map_mul, ← a2, ← box_scalar_multiple]; ring⟩
    | mul_X f i a =>
      obtain ⟨p', q', n', box_power, box_scalar_multiple⟩ := q i
      obtain ⟨p, q, n, a1, a2⟩ := a
      exact ⟨p * p', q * q', by simp [n, n'], by simp only [map_mul, aeval_X, ← a1, ← box_power]; ring, by simp only [map_mul, aeval_X, ← a2, ← box_scalar_multiple]; ring⟩
  rw [e, mul_zero] at a
  exact (mul_eq_zero.1 (b.trans (h p a.symm))).resolve_left n
theorem eval2_sum_alg_equiv (ψ : MvPolynomial τ ℤ →+* A) (x : τ' → A) (f : MvPolynomial (τ' ⊕ τ) ℤ) :
    eval₂ ψ x (sumAlgEquiv ℤ τ' τ f) = aeval (Sum.elim x fun t => ψ (X t)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [← coe_eval₂Hom]
  | add p q a b => rw [map_add, eval₂_add, a, b, map_add]
  | mul_X p i a => rw [map_mul, eval₂_mul, a, map_mul]; rcases i with i | i <;> simp
theorem construct_submodule_family [Algebra K L] {v : τ → K} {v' : τ → F} (h : zero_preserving_map v v') (u : bounded_poly_property (N + 1) d → τ) {μ : bounded_poly_property (N + 1) d} (e : ∑ i, (μ i : ℕ) = d)
    (o : v (u μ) = 1) {w : Fin (N + 1) → L} {w' : Fin (N + 1) → F} (G : ∀ P : tangent_space_structure N K, aeval w P = 0 → symmetric_poly_homogeneous (v ∘ u) ∣ P)
    (z : eval w' (symmetric_poly_homogeneous (v' ∘ u)) = 0) : zero_preserving_map (Sum.elim w (algebraMap K L ∘ v)) (Sum.elim w' v') := fun f q => by
  let ε : MvPolynomial τ ℤ →+* K := (aeval v : _ →ₐ[ℤ] K).toRingHom
  let π := Ideal.Quotient.mk (RingHom.ker ε)
  let φ : _ →+* F := Ideal.Quotient.lift (RingHom.ker ε) (aeval v' : _ →ₐ[ℤ] F).toRingHom h
  have a : ∀ t, ε.kerLift (π (X t)) = v t := fun t => aeval_X v t
  have b : ∀ t, φ (π (X t)) = v' t := fun t => aeval_X v' t
  obtain ⟨Q, c⟩ := ring_map_divisibility_monomial_lemmas _ K ε.kerLift N (symmetric_poly_homogeneous fun m => π (X (u m))) (MvPolynomial.map π (sumAlgEquiv ℤ _ _ f)) _ ε.kerLift_injective
    ((symmetric_poly_coeff_extract _ e).trans (ε.kerLift_injective (by rw [a, o, map_one]))) (by
      rw [symmetric_poly_map_commutes, show ε.kerLift ∘ (fun m => π (X (u m))) = v ∘ u from funext fun m => a _]
      refine G _ ?_
      rw [aeval_def, eval₂_map, eval₂_map, eval2_sum_alg_equiv, ← q]
      exact congrArg (fun t => aeval (Sum.elim w t) f) (funext fun t => congrArg (algebraMap K L) (a t)))
  have := congrArg (eval₂ φ w') c
  rw [eval₂_map, eval2_sum_alg_equiv, eval₂_mul, ← eval_map, symmetric_poly_map_commutes, show φ ∘ (fun m => π (X (u m))) = v' ∘ u from funext fun m => b _, z, zero_mul] at this
  exact (congrArg (fun t => aeval (Sum.elim w' t) f) (funext b)).symm.trans this
theorem option_case_split_exists (a b : τ') (f : τ → τ') : ∃ Y : Option (Option τ) → τ', Y none = a ∧ Y (some none) = b ∧ ∀ l, Y (some (some l)) = f l :=
  ⟨fun o => o.elim a fun o => o.elim b f, rfl, rfl, fun _ => rfl⟩
variable [Algebra K L]
theorem algebraic_independent_compose_avoiding_set {c : τ → L} (i : AlgebraicIndependent K c) (s : Set τ) {f : τ' → τ} (j : f.Injective) (h : ∀ a, f a ∉ s) :
    AlgebraicIndependent (algebraicClosure (adjoin K (c '' s)) L) (c ∘ f) :=
  (IntermediateField.algebraicIndependent_adjoin_iff.2 ((i.adjoin_of_disjoint (s := s) (t := sᶜ) disjoint_compl_right).comp
    (fun a => ⟨f a, h a⟩) fun _ _ e => j (congrArg Subtype.val e))).algebraicClosure
theorem exists_root_extending_independent_tuple [IsAlgClosed L] {y : Fin N → L} (i : AlgebraicIndependent K y) (u : bounded_poly_property (N + 1) d → K) {μ : bounded_poly_property (N + 1) d}
    (e : ∑ i, (μ i : ℕ) = d) (p : (μ 1 : ℕ) ≠ 0) (o : u μ = 1) : ∃ θ, aeval (Fin.cons θ y : Fin (N + 1) → L) (symmetric_poly_homogeneous u) = 0 := by
  obtain ⟨θ, h⟩ := IsAlgClosed.exists_eval₂_eq_zero_of_injective (aeval y : _ →ₐ[K] L).toRingHom i (finSuccEquiv K N (symmetric_poly_homogeneous u)) fun z => by
    have := finSuccEquiv_coeff_coeff (to_finsupp_monomial_lemmas μ).tail.tail (symmetric_poly_homogeneous u) ((to_finsupp_monomial_lemmas μ).tail 0)
    rw [Finsupp.cons_tail, symmetric_poly_coeff_extract _ e, o, Polynomial.coeff_eq_zero_of_degree_lt (z ▸ Nat.cast_pos.2 (Nat.pos_of_ne_zero p))] at this
    exact zero_ne_one this
  exact ⟨θ, (finSuccEquiv_eval_aeval _ _).symm.trans h⟩
theorem transcendence_basis_from_generic (K ι : Type) [Field K] : ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra K L) (y : ι → L), IsTranscendenceBasis K y :=
  have := IsLocalization.isAlgebraic (FractionRing (MvPolynomial ι K)) (nonZeroDivisors (MvPolynomial ι K))
  ⟨AlgebraicClosure (FractionRing (MvPolynomial ι K)), _, inferInstance, _, _,
    ((IsTranscendenceBasis.mvPolynomial ι K).algebraMap_comp (A := FractionRing (MvPolynomial ι K))).algebraMap_comp⟩
variable [CharZero L]
theorem algebraic_element_from_dependence [Finite τ] {y : τ → L} (i : AlgebraicIndependent ℚ y) {x : L} (h : bounded_dependence_with_constant g y x) (m : ∀ t, ∃ a, algebraMap K L a = y t) :
    IsAlgebraic K x := by
  choose a m using m
  obtain rfl : y = algebraMap K L ∘ a := (funext m).symm
  obtain ⟨H, n, -, e⟩ := h
  refine ⟨(optionEquivLeft ℤ τ H).map (aeval a : _ →ₐ[ℤ] K).toRingHom, fun z => lead i n ?_, ?_⟩
  · rw [← eval_analytic_at, map_eq_zero]
    exact (Polynomial.coeff_map _ _).symm.trans (by rw [z]; rfl)
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← e, ← optionEquivLeft_aeval]
    exact congrArg (Polynomial.eval₂ · _ _) (RingHom.ext (eval_analytic_at _ a))
def cons_none_inr_embedding (q N : ℕ) : Fin (N + 1) → Option (Fin q ⊕ Fin N) := Fin.cons none fun p => some (.inr p)
theorem eval_zero_implies_coefficient_zero {s q : ℕ} {c : Option (Fin q ⊕ Fin N) → L} {b : Fin s → L} (i : AlgebraicIndependent ℚ c)
    (a : ∀ l, bounded_dependence_with_constant g (c ∘ fun t => some (.inl t)) (b l)) (u : bounded_poly_property (N + 1) d → Fin s) {μ : bounded_poly_property (N + 1) d} (e : ∑ i, (μ i : ℕ) = d)
    (z : eval (c ∘ cons_none_inr_embedding q N) (symmetric_poly_homogeneous (b ∘ u)) = 0) : b (u μ) = 0 := by
  have m : ∀ l, b l ∈ algebraicClosure (adjoin ℚ (c '' Set.range fun t => some (.inl t))) L := fun l => mem_algebraicClosure_iff.2
    (algebraic_element_from_dependence (i.comp _ fun _ _ e => by simpa using e) (a l) fun t => ⟨⟨_, subset_adjoin _ _ ⟨_, ⟨t, rfl⟩, rfl⟩⟩, rfl⟩)
  have := algebraicIndependent_iff.1 (algebraic_independent_compose_avoiding_set i (Set.range fun t => some (.inl t)) (f := cons_none_inr_embedding q N) (Fin.cons_injective_iff.2 ⟨by simp, fun _ _ e => by
    simpa using e⟩) (Fin.cases (by simp [cons_none_inr_embedding]) (by simp [cons_none_inr_embedding]))) (symmetric_poly_homogeneous fun m' => ⟨b (u m'), m _⟩) ((aeval_eq_eval_algebra_map_symmetric_polynomials _ _).trans z)
  have o := symmetric_poly_coeff_extract (fun m' => (⟨b (u m'), m _⟩ : algebraicClosure _ L)) e
  rw [this] at o
  simpa using congrArg Subtype.val o.symm
theorem weight_function_sieve_bilinear_intersection_axioms {s q : ℕ} {β : Fin s → L} {S : Fin q → Fin s} (f : B.smooth_nonvanishing_theta_structure g (β ∘ S) β) (u : bounded_poly_property (N + 1) d → Fin s) {μ : bounded_poly_property (N + 1) d}
    (e : ∑ i, (μ i : ℕ) = d) (o : β (u μ) = 1) {w : Fin (N + 1) → L} (z : eval w (symmetric_poly_homogeneous (β ∘ u)) = 0) (h : N ≤ g) (h' : d ≤ g) :
    bounded_dependence_with_constant (T 11 g) (Sum.elim (β ∘ S) fun p : Fin N => w p.succ) (w 0) := by
  refine monotone_upper_algebraic_adjoin_dependence ?_ (T_inequality_via_sum_indices 5 5 (C.degree_bound_shift_lemma (a := T 5 g) (.add (j := 0) (.le_of_le_R le_rfl) .le_of_le_default)))
  choose H H0 derivation_height_bounds hermite_polynomial_family using f.2.2
  have c := f.2.1
  have t := shifted_iterate_le_self 5 g
  have t' : 65536 ≤ T 5 g := shifted_iterate_satisfies_predicate 5 g
  have ub := up_degree_bound_symmetric_polynomials (τ := Option (Fin q ⊕ Fin N) ⊕ Fin s) (.inr ∘ u) (.inl ∘ cons_none_inr_embedding q N) h h'
  generalize T 5 g = G at t t' ub
  let ρ : Fin s → Option (Fin q) → Option (Fin q ⊕ Fin N) ⊕ Fin s := fun l o => o.elim (.inr l) fun t => .inl (some (.inl t))
  have k : ∀ (A : Type) [Field A] (c : Option (Fin q ⊕ Fin N) → A) (b : Fin s → A) l, aeval (Sum.elim c b) (rename (ρ l) (H l)) =
      aeval (fun o : Option (Fin q) => o.elim (b l) (c ∘ fun t => some (.inl t))) (H l) :=
    fun _ _ _ _ l => (aeval_rename _ _ _).trans (congrArg (aeval · (H l)) (funext (by rintro (_ | _) <;> rfl)))
  obtain ⟨Y, parameter_y_at_least_one, y2, h_zero_set_cover⟩ : ∃ Y : Option (Option (Fin s)) → MvPolynomial (Option (Fin q ⊕ Fin N) ⊕ Fin s) ℤ, Y none = X (.inr (u μ)) - 1 ∧
      Y (some none) = up (.inr ∘ u) (.inl ∘ cons_none_inr_embedding q N) ∧ ∀ l, Y (some (some l)) = rename (ρ l) (H l) :=
    option_case_split_exists _ _ _
  obtain ⟨m, m0, lower_half_digit, membership_predicate_from_set_family⟩ := B.rel _ _ _ G G Y (by omega) (by
      rintro (_ | _ | l)
      exacts [parameter_y_at_least_one ▸ monotone_in_degree_log_derivative_valuation_pairs_2 (height_of_sub (height_of_variable_algebraic_adjoin_dependence _) box_power) (by omega), y2 ▸ ub, h_zero_set_cover l ▸ monotone_in_degree_log_derivative_valuation_pairs_2 (rename_log_derivative_valuation_pairs (derivation_height_bounds l) _) t]) (by
      rintro Ω _ _ c ⟨b, r⟩ i
      have := eval_zero_implies_coefficient_zero i (fun l => ⟨H l, H0 l, derivation_height_bounds l, by rw [← k, ← h_zero_set_cover]; exact r _⟩) u e ((up_aeval_eq_eval (Sum.elim c b) (.inr ∘ u) (.inl ∘ cons_none_inr_embedding q N)).symm.trans (y2 ▸ r _))
      simpa [parameter_y_at_least_one, this] using r none)
  refine ⟨m, m0, lower_half_digit, membership_predicate_from_set_family L _ ⟨β, ?_⟩⟩
  rintro (_ | _ | l)
  · simp [parameter_y_at_least_one, o]
  · rw [y2, up_aeval_eq_eval]
    exact Eq.trans (congrArg (eval · _) (funext (Fin.cases rfl fun _ => rfl))) z
  · rw [h_zero_set_cover, k]; exact hermite_polynomial_family l

end
end effective_nullstellensatz_2.M.P
