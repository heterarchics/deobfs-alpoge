import Proofs.spectral_diophantine_framework
import Proofs.galois_orbit_specialization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Top.height_pairing_transfer
open MvPolynomial Module Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.p_adic_density_averaging
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)

theorem homogeneous_eval_scalar_mul {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (a : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [a.degree_eq_sum_deg_support hm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

def lattice_reindexing_linear_maps {κ : Type} (k : filtration_structure_filtration_weight_decomposition) (η : ℝ) (x : κ → ℂ) : Prop := ∃ s : ℂ, s ≠ 0 ∧ ∀ i, s * x i ∈ k ∧ IsIntegral ℤ (s * x i) ∧
  ∀ σ : ℂ ≃+* ℂ, ‖σ (s * x i)‖ ≤ Real.exp η

section
variable {A A' B κ κ' : Type} {X₁ : Set A} {X₂ : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} {𝒯 : Finset (Finset κ)}
  {hl_bound : Finset (Finset κ')} {π : B → A} {π' : B → A'} {W : Set B}
def reindexed_product_function (p : κ → ℂ) (q : κ' → ℂ) (i : κ × κ') : ℂ := p i.1 * q i.2
def differential_matrix_data (φ : B → κ → ℂ) (W : Set B) (x : κ → ℂ) : Prop :=
  ∀ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ τ ∈ W, eval (φ τ) P = 0) → eval x P = 0
theorem differential_matrix_data.smul {φ : B → κ → ℂ} {x : κ → ℂ} (h : differential_matrix_data φ W x) (s : ℂ) : differential_matrix_data φ W (s • x) := fun k P a b => by
  rw [homogeneous_eval_scalar_mul a, h k P a b, mul_zero]
theorem tensor_product_smul_compat (s s' : ℂ) (p : κ → ℂ) (q : κ' → ℂ) : reindexed_product_function (s • p) (s' • q) = (s * s') • reindexed_product_function p q :=
  funext fun _ => mul_mul_mul_comm _ _ _ _

theorem p_adic_lift_bound (fib : pushout_property) [Fintype κ] [Fintype κ'] (m : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting X₁ θ 𝒯) (m' : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting X₂ θ' hl_bound)
    (hW : ∀ τ ∈ W, π τ ∈ X₁ ∧ π' τ ∈ X₂) (relation_monotone_zero_level : matrix_quadratic_form_bounds.F.homogeneous_span_condition (fun τ => reindexed_product_function (θ (π τ)) (θ' (π' τ))) algebraic_closure_Q_in_C W)
    (cn : ∀ x ∈ X₁, {x' ∈ X₂ | differential_matrix_data (fun τ => reindexed_product_function (θ (π τ)) (θ' (π' τ))) W (reindexed_product_function (θ x) (θ' x'))}.Countable)
    (c₀ : κ) (c₁ : κ') (T : 𝒯) (T' : hl_bound) : ∃ c : ℕ, ∀ τ ∈ W, ∀ (k : filtration_structure_filtration_weight_decomposition) η, θ (π τ) c₀ ≠ 0 → θ' (π' τ) c₁ ≠ 0 →
      ∏ i ∈ T.1, θ (π τ) i ≠ 0 → ∏ i ∈ T'.1, θ' (π' τ) i ≠ 0 → FiniteDimensional ℚ k → 0 ≤ η → lattice_reindexing_linear_maps k η (θ (π τ)) →
      ∃ k' : filtration_structure_filtration_weight_decomposition, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧ lattice_reindexing_linear_maps k' (c * (η + 1)) (θ' (π' τ)) := by
  generalize hφ : (fun τ => reindexed_product_function (θ (π τ)) (θ' (π' τ))) = φ at relation_monotone_zero_level cn
  let Y : (κ → ℂ) → (Option κ' → ℂ) → Prop := fun p q => q (some c₁) = 1 ∧
    q none * (p c₀ * (∏ i ∈ T.1, p i) * ∏ j ∈ T'.1, q (some j)) = 1 ∧ differential_matrix_data φ W (reindexed_product_function p (q ∘ some))
  let F : (κ → ℂ) → A' → Option κ' → ℂ := fun p x' o =>
    o.elim (p c₀ * (∏ i ∈ T.1, p i) * ∏ j ∈ T'.1, θ' x' j / θ' x' c₁)⁻¹ fun j => θ' x' j / θ' x' c₁
  have ev : ∀ {τ : Type} (x : τ → ℂ) (g : MvPolynomial τ algebraic_closure_Q_in_C), eval x (map (algebraMap algebraic_closure_Q_in_C ℂ) g) = aeval x g :=
    fun x g => eval_map _ _ _
  have cl : ∀ p q, (∀ g : MvPolynomial (κ ⊕ Option κ') algebraic_closure_Q_in_C, (∀ p q, Y p q → aeval (Sum.elim p q) g = 0) →
      aeval (Sum.elim p q) g = 0) → Y p q := fun p q h => by
    refine ⟨?_, ?_, fun k P a b => ?_⟩
    · have := h (X (.inr (some c₁)) - 1)
      simp only [map_sub, aeval_X, map_one, sub_eq_zero] at this
      exact this fun p q y => y.1
    · have := h (X (.inr none) * (X (.inl c₀) * (∏ i ∈ T.1, X (.inl i)) * ∏ j ∈ T'.1, X (.inr (some j))) - 1)
      simp only [map_sub, map_mul, map_prod, aeval_X, map_one, sub_eq_zero] at this
      exact this fun p q y => y.2.1
    · refine (Submodule.span_le (p := LinearMap.ker (aeval (reindexed_product_function p (q ∘ some))).toLinearMap)).2 ?_ (relation_monotone_zero_level k P a b)
      rintro Q ⟨q_bracket_bound, pm_identity, ev_negation_identity⟩
      obtain ⟨Q, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap algebraic_closure_Q_in_C ℂ) (x := Q)).2 fun c hc => by
        obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 hc
        exact ⟨⟨_, pm_identity μ⟩, rfl⟩
      have e : ∀ (p : κ → ℂ) (q : Option κ' → ℂ), aeval (Sum.elim p q) (bind₁ (fun i : κ × κ' =>
          (X (.inl i.1) * X (.inr (some i.2)) : MvPolynomial (κ ⊕ Option κ') algebraic_closure_Q_in_C)) Q) =
            eval (reindexed_product_function p (q ∘ some)) (map (algebraMap algebraic_closure_Q_in_C ℂ) Q) := fun p q => by
        rw [aeval_bind₁, ev]
        exact congrArg (aeval · Q) (funext fun i => by simp [reindexed_product_function])
      exact (e p q).symm.trans (h _ fun p q y => (e p q).trans (y.2.2 k _ q_bracket_bound ev_negation_identity))
  have im : ∀ p q, Y p q → (∃ x ∈ X₁, valid_params_probabilistic_independence_bounds (θ x) p) ∧ ∃ x' ∈ X₂, valid_params_probabilistic_independence_bounds (θ' x') (q ∘ some) := fun p q ⟨one_le_y_x, y2, h_zero_set_cover⟩ => by
    obtain ⟨a, a3⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one y2)
    obtain ⟨a1, a2⟩ := mul_ne_zero_iff.1 a
    refine ⟨m.image p (fun e => a1 (congrFun e c₀)) ⟨T, T.2, a2⟩ fun k P a b => ?_,
      m'.image _ (fun e => one_ne_zero (one_le_y_x.symm.trans (congrFun e c₁))) ⟨T', T'.2, a3⟩ fun k P a b => ?_⟩
    · have e : ∀ (p : κ → ℂ) (q : κ' → ℂ), eval (reindexed_product_function p q) (rename (·, c₁) P) = q c₁ ^ k * eval p P := fun p q => by
        rw [eval_rename, ← homogeneous_eval_scalar_mul a]
        exact congrArg (eval · P) (funext fun i => mul_comm _ _)
      have := h_zero_set_cover k _ (a.rename_isHomogeneous (f := (·, c₁))) fun τ h => by
        simp only [← hφ, e, b _ (hW τ h).1, mul_zero]
      rwa [e, Function.comp, one_le_y_x, one_pow, one_mul] at this
    · have e : ∀ (p : κ → ℂ) (q : κ' → ℂ), eval (reindexed_product_function p q) (rename (c₀, ·) P) = p c₀ ^ k * eval q P := fun p q => by
        rw [eval_rename, ← homogeneous_eval_scalar_mul a]
        rfl
      have := h_zero_set_cover k _ (a.rename_isHomogeneous (f := (c₀, ·))) fun τ h => by
        simp only [← hφ, e, b _ (hW τ h).2, mul_zero]
      rwa [e, mul_eq_zero_iff_left (pow_ne_zero k a1)] at this
  obtain ⟨c, hc⟩ := fib κ (Option κ') (map (algebraMap algebraic_closure_Q_in_C ℂ) '' {g | ∀ p q, Y p q → aeval (Sum.elim p q) g = 0})
    (by rintro _ ⟨g, -, rfl⟩ μ; rw [coeff_map]; exact mem_algebraicClosure_iff.1 (g.coeff μ).2) fun p => by
      refine Set.Countable.mono (s₂ := {q | Y p q}) (fun q h => cl p q fun g hg => (ev _ g).symm.trans (h _ ⟨g, hg, rfl⟩)) ?_
      obtain e | ⟨q₀, y₀⟩ := {q | Y p q}.eq_empty_or_nonempty
      · exact e ▸ Set.countable_empty
      obtain ⟨x, hx, s, s0, rfl⟩ := (im p q₀ y₀).1
      refine ((cn x hx).image (F (s • θ x))).mono fun q y => ?_
      obtain ⟨x', hx', b⟩ := (im _ q y).2
      have e : ∀ j, θ' x' j / θ' x' c₁ = q (some j) := fun j => (normalize_proportional b j c₁).symm.trans (by
        rw [Function.comp, Function.comp, y.1, div_one])
      obtain ⟨s', s1, b⟩ := b
      have := y.2.2.smul (s * s')⁻¹
      rw [b, tensor_product_smul_compat, inv_smul_smul₀ (mul_ne_zero s0 s1)] at this
      refine ⟨x', ⟨hx', this⟩, funext ?_⟩
      rintro (_ | j)
      · simp only [F, e, Option.elim]
        exact (eq_inv_of_mul_eq_one_left y.2.1).symm
      · exact e j
  refine ⟨c, fun τ h k η a1 a2 a3 a_le_t_minus_invR_times_J_with_Q derive_transcendence_axioms_from_chain h0 ⟨s, s0, hs⟩ => ?_⟩
  have y : Y (s • θ (π τ)) (F (s • θ (π τ)) (π' τ)) := by
    refine ⟨div_self a2, inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero s0 a1) (Finset.prod_ne_zero_iff.2 fun i hi =>
      mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 a3 i hi))) (Finset.prod_ne_zero_iff.2 fun i hi =>
        div_ne_zero (Finset.prod_ne_zero_iff.1 a_le_t_minus_invR_times_J_with_Q i hi) a2)), ?_⟩
    rw [show F (s • θ (π τ)) (π' τ) ∘ some = (θ' (π' τ) c₁)⁻¹ • θ' (π' τ) from funext fun j => div_eq_inv_mul _ _, tensor_product_smul_compat]
    exact differential_matrix_data.smul (fun k P _ b => by simpa only [← hφ] using b τ h) _
  obtain ⟨k', s', bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩ := hc _ _ k 1 η (by rintro _ ⟨g, hg, rfl⟩; exact (ev _ g).trans (hg _ _ y)) derive_transcendence_axioms_from_chain
    one_ne_zero h0 (by
      rintro (_ | i) <;> rw [one_mul]
      · exact ⟨one_mem k, isIntegral_one, fun σ => by simpa using h0⟩
      · exact hs i)
  refine ⟨k', bound_iterated, k_leq_R_bound, card_le_two_pow_T, s' / θ' (π' τ) c₁, div_ne_zero block_matrix_assembly a2, fun j => ?_⟩
  rw [div_mul_comm, mul_comm]
  exact le_two_pow_T (some (some j))

theorem index_type_constructor (fib : pushout_property) [Fintype κ] [Fintype κ'] (m : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting X₁ θ 𝒯) (m' : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting X₂ θ' hl_bound)
    (hW : ∀ τ ∈ W, π τ ∈ X₁ ∧ π' τ ∈ X₂) (relation_monotone_zero_level : matrix_quadratic_form_bounds.F.homogeneous_span_condition (fun τ => reindexed_product_function (θ (π τ)) (θ' (π' τ))) algebraic_closure_Q_in_C W)
    (cn : ∀ x ∈ X₁, {x' ∈ X₂ | differential_matrix_data (fun τ => reindexed_product_function (θ (π τ)) (θ' (π' τ))) W (reindexed_product_function (θ x) (θ' x'))}.Countable) :
    ∃ c : ℕ, ∀ τ ∈ W, ∀ (k : filtration_structure_filtration_weight_decomposition) η, FiniteDimensional ℚ k → 0 ≤ η → lattice_reindexing_linear_maps k η (θ (π τ)) →
      ∃ k' : filtration_structure_filtration_weight_decomposition, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧ lattice_reindexing_linear_maps k' (c * (η + 1)) (θ' (π' τ)) := by
  choose c hc using fun t : κ × κ' × 𝒯 × hl_bound => p_adic_lift_bound fib m m' hW relation_monotone_zero_level cn t.1 t.2.1 t.2.2.1 t.2.2.2
  refine ⟨Finset.univ.sup c, fun τ h k η derive_transcendence_axioms_from_chain h0 hs => ?_⟩
  obtain ⟨c₀, a1⟩ := Function.ne_iff.1 (m.ne _ (hW τ h).1)
  obtain ⟨c₁, a2⟩ := Function.ne_iff.1 (m'.ne _ (hW τ h).2)
  obtain ⟨T, t, a3⟩ := m.Z_F_family _ (hW τ h).1
  obtain ⟨T', t', a_le_t_minus_invR_times_J_with_Q⟩ := m'.Z_F_family _ (hW τ h).2
  obtain ⟨k', bound_iterated, k_leq_R_bound, card_le_two_pow_T, s, s0, block_matrix_assembly⟩ := hc (c₀, c₁, ⟨T, t⟩, ⟨T', t'⟩) τ h k η a1 a2 a3 a_le_t_minus_invR_times_J_with_Q derive_transcendence_axioms_from_chain h0 hs
  have l := Finset.le_sup (f := c) (Finset.mem_univ (c₀, c₁, ⟨T, t⟩, ⟨T', t'⟩))
  exact ⟨k', bound_iterated, k_leq_R_bound, card_le_two_pow_T.trans (Nat.mul_le_mul_right _ l), s, s0, fun i => ⟨(block_matrix_assembly i).1, (block_matrix_assembly i).2.1, fun σ =>
    ((block_matrix_assembly i).2.2 σ).trans (by gcongr)⟩⟩
end

variable {D D' E : data_bundle_almost_complex_lattice_automorphic} (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n)
theorem approx_in_span {y : vec_2 D.n ℝ} {a : vec_2 D.n ℚ} (e : spectral_sl2_analytic D y a) : a ∈ D.exists_commute (D.minimal_sub_object y) := mem_iff_ad_zero.2 fun x hx => by
  have s : D.Sub (LinearMap.ker (ad D.L ℚ a).mulVecLin) := fun z (b : ad D.L ℚ a *ᵥ z = 0) w (c : ad D.L ℚ a *ᵥ w = 0) =>
    show ad D.L ℚ a *ᵥ ad D.L ℚ z *ᵥ w = 0 by rw [twisted_discriminant, b, c, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, mulVec_zero, add_zero]
  have m : y ∈ real_span_lie (LinearMap.ker (ad D.L ℚ a).mulVecLin) := toR_mem_span_toR.2 fun φ => show ad D.L ℚ a *ᵥ (φ ∘ y) = 0 by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← ad_map_linear_eq, show ad D.L ℝ y *ᵥ int_to_rat_coe a = 0 from e, neg_eq_zero]
    exact funext fun _ => φ.map_zero
  have l : D.minimal_sub_object y ≤ LinearMap.ker (ad D.L ℚ a).mulVecLin := sInf_le ⟨s, m⟩
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, show ad D.L ℚ a *ᵥ x = 0 from l hx, neg_zero]

theorem degree_six_exceptional_bound (x a : vec_2 D.n ℝ) (x' a' : vec_2 D'.n ℝ) : probability_x e x x' - probability_x e a a' = probability_x e (x - a) (x' - a') := funext fun i => by
  simp only [probability_x, Pi.sub_apply, Function.comp]
  cases e.symm i <;> rfl
theorem coprod_map_apply_inl (x : vec_2 D.n ℝ) (x' : vec_2 D'.n ℝ) : (fun i => probability_x e x x' (e (.inl i))) = x := funext fun i => by simp [probability_x]
theorem coprod_map_apply_inr (x : vec_2 D.n ℝ) (x' : vec_2 D'.n ℝ) : (fun i => probability_x e x x' (e (.inr i))) = x' := funext fun i => by simp [probability_x]
theorem pairing_surjective (w : vec_2 E.n ℝ) : probability_x e (fun i => w (e (.inl i))) (fun i => w (e (.inr i))) = w := funext fun i => by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [probability_x]
theorem gamma_eval_pair_compat {γ : gl_int E.n} {a : gl_int D.n} {b : gl_int D'.n} (h : γ.1 = reindex_family_via_equiv_structure_transfer_via_reindexing e a.1 b.1) (x : vec_2 D.n ℝ) (x' : vec_2 D'.n ℝ) :
    multiplicative_action_instance γ (probability_x e x x') = probability_x e (multiplicative_action_instance a x) (multiplicative_action_instance b x') := funext fun i => by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [multiplicative_action_instance, h, reindex_family_via_equiv_structure_transfer_via_reindexing, probability_x, mulVec, dotProduct, ← e.sum_comp]

variable {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {z : vec_2 D'.n ℝ}
theorem adjointed_module_structure_transfer (lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (exists_commute : ad D'.L ℝ z * map_to_real_x α = 0 ∧ D'.shift_deriv (D'.minimal_sub_object z) = ⊥)
    {y₁ : vec_2 D.n ℝ} (cm : D.matrix_entrywise_bounded_analytic y₁) (mem : map_to_real_x α *ᵥ y₁ + z ∈ D'.X) {U : nat_le_mul_class D.n} (sc_inv_lam_pow_c : D.stewart_theorem_identity U y₁) :
    D'.matrix_entrywise_bounded_analytic (map_to_real_x α *ᵥ y₁ + z) ∧ respects_quadratic_scaling D D' U α y₁ (map_to_real_x α *ᵥ y₁ + z) := by
  have commutator_x : ∀ x x', α *ᵥ ad D.L ℚ x *ᵥ x' = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ x' := fun x x' => by
    rw [mulVec_mulVec, lie, mulVec_mulVec]
  have hz : ∀ x, spectral_sl2_analytic D' z (α *ᵥ x) := fun x => by rw [spectral_sl2_analytic, ← coe_matrix_vecMul_commute, mulVec_mulVec, exists_commute.1, zero_mulVec]
  have ad_orthogonality : ∀ a ∈ (D.minimal_sub_object y₁).map α.mulVecLin ⊔ D'.minimal_sub_object z, ∀ b ∈ (D.minimal_sub_object y₁).map α.mulVecLin ⊔ D'.minimal_sub_object z,
      ad D'.L ℚ a *ᵥ b = 0 := fun a ha b hb => by
    obtain ⟨_, ⟨a, a1, rfl⟩, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨_, ⟨b, bound_iterated, rfl⟩, b', k_leq_R_bound, rfl⟩ := Submodule.mem_sup.1 hb
    rw [mulVecLin_apply, mulVecLin_apply, ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, mulVec_add, ← commutator_x, mem_iff_ad_zero.1 (bottom_iff_le_closure.1 cm.2 bound_iterated) a a1,
      ad_antisymmetric_simultaneous_diagonalization_lie _ b', mem_iff_ad_zero.1 (approx_in_span (hz a)) b' k_leq_R_bound, mem_iff_ad_zero.1 (approx_in_span (hz b)) a' a2, mem_iff_ad_zero.1 (bottom_iff_le_closure.1 exists_commute.2 k_leq_R_bound) a' a2]
    simp
  have l : D'.minimal_sub_object (map_to_real_x α *ᵥ y₁ + z) ≤ (D.minimal_sub_object y₁).map α.mulVecLin ⊔ D'.minimal_sub_object z := by
    refine sInf_le ⟨fun a ha b hb => ?_, ?_⟩
    · rw [ad_orthogonality a ha b hb]
      exact zero_mem _
    · rw [real_span_sup, span_map_eq_map_span]
      exact Submodule.add_mem_sup ⟨y₁, (projection_satisfies_relation cm.1).2.2, rfl⟩ (mem_real_span_sInf.2 fun _ => And.right)
  refine ⟨⟨mem, bottom_iff_le_closure.2 fun b hb => mem_iff_ad_zero.2 fun a ha => ad_orthogonality a (l ha) b (l hb)⟩, sc_inv_lam_pow_c, mem, fun x _ => ⟨fun x' _ => commutator_x x x', ?_⟩⟩
  rw [ad_additive_adjoint_structure_constants, add_mulVec, show ad D'.L ℝ z *ᵥ _ = 0 from hz x, add_zero, ad_antisymmetric_simultaneous_diagonalization_lie, ad_real_commutes_with_coe, mulVec_mulVec, ← rat_det_mul, ← lie,
    rat_det_mul, ← mulVec_mulVec, ← ad_real_commutes_with_coe, ad_antisymmetric_simultaneous_diagonalization_lie (int_to_rat_coe x), mulVec_neg, neg_neg]

theorem lead_from_matrix (lp : direct_sum_preserves_structure) (perm_cond_apply : is_product_embedding e) {U : nat_le_mul_class D.n} {G : nat_le_mul_class E.n} (g_bound : ∀ x x', probability_x e x x' ∈ real_span_lie G ↔ x ∈ real_span_lie U ∧ x' = map_to_real_x α *ᵥ x)
    (y₁ x : vec_2 D.n ℝ) : {x' | probability_x e x x' ∈ jet_universe_contains_special_set (E.tag_of 3) (E.shifted_set G (probability_x e y₁ (map_to_real_x α *ᵥ y₁ + z)))}.Countable := by
  have : ∀ n, Countable (gl_int n) := fun n =>
    have : Countable (sq_matrix n ℤ) := inferInstanceAs (Countable (Fin n → Fin n → ℤ))
    Units.val_injective.countable
  refine (Set.countable_range fun g : gl_int D.n × gl_int D'.n => multiplicative_action_instance g.2 (map_to_real_x α *ᵥ multiplicative_action_instance g.1 x + z)).mono ?_
  rintro x' ⟨γ, hγ, w, ⟨-, hw⟩, g⟩
  obtain ⟨a, -, b, -, g'⟩ := ((lp D D' E e perm_cond_apply).1 3 γ dvd_rfl).1 hγ
  obtain ⟨w, w', rfl⟩ : ∃ a b, probability_x e a b = w := ⟨_, _, pairing_surjective e w⟩
  rw [degree_six_exceptional_bound, g_bound, mulVec_sub, sub_eq_iff_eq_add, ← add_assoc, sub_add_cancel] at hw
  rw [gamma_eval_pair_compat e g', hw.2] at g
  have g1 := congrArg (fun w i => w (e (.inl i))) g
  have g2 := congrArg (fun w i => w (e (.inr i))) g
  simp only [coprod_map_apply_inl, coprod_map_apply_inr] at g1 g2
  refine ⟨(a⁻¹, b), ?_⟩
  simp only [g1, g2, ← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel, bounded_lattice_approximation.gl_rep_one]

theorem pairing_function_extension {κ κ' : Type} (θ : vec_2 D.n ℝ → κ → ℂ) (θ' : vec_2 D'.n ℝ → κ' → ℂ) :
    slice_by_index e θ θ' = fun w => reindexed_product_function (θ fun i => w (e (.inl i))) (θ' fun i => w (e (.inr i))) := rfl

end almost_complex_lattice_automorphic.Top.height_pairing_transfer
