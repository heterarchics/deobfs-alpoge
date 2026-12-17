import Proofs.iterated_power_tower
import Proofs.coordinate_height_dichotomy

set_option autoImplicit false
noncomputable section
namespace good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds MvPolynomial
open approximation_growth_bounds (growth_param_conditions iterated_power_tower_bounded_height_finiteness Le)
variable {ι σ τ γ ν F A : Type} [Field F] [CommRing A]

abbrev theta_function_properties_trace_identities_and_valuation_bounds (Y : ℕ) (f : MvPolynomial ι ℤ) : Prop := integer_matrix_properties f Y (2 ^ Y)
def dvd_map [Fintype ι] (z v : ι → A) (f : MvPolynomial ι ℤ) : A := ∑ l, v l * aeval z (pderiv l f)
def derivative_vanishing_submodule [Fintype ι] (Y : ℕ) (z : ι → F) : Submodule F (ι → F) where
  carrier := {v | ∀ f, theta_function_properties_trace_identities_and_valuation_bounds Y f → aeval z f = 0 → dvd_map z v f = 0}
  add_mem' a b f h e := by
    have := congrArg₂ (· + ·) (a f h e) (b f h e)
    simpa only [dvd_map, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_zero] using this
  zero_mem' f _ _ := by simp [dvd_map]
  smul_mem' c v a f h e := by
    have := congrArg (c * ·) (a f h e)
    simpa only [dvd_map, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, mul_zero] using this
def param_growth [Fintype γ] [Fintype ν] (Y : ℕ) (κ : γ → F) (x : ν → F) : Submodule F (ν → F) := (derivative_vanishing_submodule Y (Sum.elim κ x)).comap
  (⟨⟨Sum.elim 0, fun _ _ => funext (Sum.rec (fun _ => (add_zero _).symm) fun _ => rfl)⟩,
    fun c _ => funext (Sum.rec (fun _ => (mul_zero c).symm) fun _ => rfl)⟩ : (ν → F) →ₗ[F] γ ⊕ ν → F)
theorem membership_via_inclusion [Fintype γ] [Fintype ν] {Y : ℕ} {κ : γ → F} {x v : ν → F} :
    v ∈ param_growth Y κ x ↔ Sum.elim (0 : γ → F) v ∈ derivative_vanishing_submodule Y (Sum.elim κ x) := Iff.rfl
def Stab (X Z : ℕ) (z : ι → F) : Prop := ∀ (σ : Type) (I : σ → ι), Indep (z ∘ I) X → Indep (z ∘ I) Z
structure good_tuple_structure_polynomial_representation_and_determinant_solvers [Fintype ι] (X Y : ℕ) (z : ι → F) : Prop where
  tower_one_lower_bound : growth_param_conditions X
  card : Fintype.card ι ≤ X
  le : iterated_power_tower_bounded_height_finiteness 4 X ≤ Y
  lift_matrix_invariance : Stab X (iterated_power_tower_bounded_height_finiteness 40 Y) z

theorem theta_function_properties_trace_identities_and_valuation_bounds.mono {Y Y' : ℕ} {f : MvPolynomial ι ℤ} (h : theta_function_properties_trace_identities_and_valuation_bounds Y f) (l : Y ≤ Y') : theta_function_properties_trace_identities_and_valuation_bounds Y' f :=
  integer_matrix_properties.mono h l (pow_le_pow_right₀ one_le_two l)
theorem rank_preserved_under_injective_rename {D : ℕ} {B : ℝ} {f : MvPolynomial σ ℤ} (h : integer_matrix_properties f D B) (e : σ → τ) : integer_matrix_properties (rename e f) D B :=
  fun t ρ h1 h2 => by rw [aeval_rename]; exact h _ ρ h1 fun i => h2 _
theorem strong_pred_sub (i j : ι) : theta_function_properties_trace_identities_and_valuation_bounds 1 (X i - X j) := ((integer_matrix_properties.X i).sub_2 (integer_matrix_properties.X j)).mono le_rfl (by norm_num)

section
variable [Fintype ι] {z v : ι → A} {Y Y' : ℕ}
theorem lambda_action_on_constant (a : ℤ) : dvd_map z v (C a) = 0 := by simp only [dvd_map, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
theorem derivation_sum_on_variable (i : ι) : dvd_map z v (X i) = v i := by
  classical
  rw [dvd_map, Finset.sum_eq_single i (fun l _ h => by rw [pderiv_X_of_ne h.symm]; simp) (by simp), pderiv_X_self]; simp
theorem frechet_deriv_add (f g : MvPolynomial ι ℤ) : dvd_map z v (f + g) = dvd_map z v f + dvd_map z v g := by
  simp only [dvd_map, map_add, mul_add, Finset.sum_add_distrib]
theorem det_divisible_sub (f g : MvPolynomial ι ℤ) : dvd_map z v (f - g) = dvd_map z v f - dvd_map z v g := by
  simp only [dvd_map, map_sub, mul_sub, Finset.sum_sub_distrib]
theorem frechet_deriv_mul (f g : MvPolynomial ι ℤ) : dvd_map z v (f * g) = aeval z f * dvd_map z v g + aeval z g * dvd_map z v f := by
  simp only [dvd_map, Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
    mul_left_comm]
theorem derivative_finset_sum_height_bounds_and_homogenization {α : Type} (s : Finset α) (f : α → MvPolynomial ι ℤ) : dvd_map z v (∑ a ∈ s, f a) = ∑ a ∈ s, dvd_map z v (f a) := by
  simp only [dvd_map, map_sum, Finset.mul_sum]; exact Finset.sum_comm
theorem derivative_chain_rule_height_bounds_and_homogenization [Fintype τ] (G : τ → MvPolynomial ι ℤ) (f : MvPolynomial τ ℤ) :
    dvd_map z v (aeval G f) = dvd_map (fun j => aeval z (G j)) (fun j => dvd_map z v (G j)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [aeval_C, lambda_action_on_constant]; exact lambda_action_on_constant a
  | add p q hp hq => rw [map_add, frechet_deriv_add, frechet_deriv_add, hp, hq]
  | mul_X p i hp => rw [map_mul, frechet_deriv_mul, frechet_deriv_mul, hp, aeval_X, aeval_X, derivation_sum_on_variable, comp_aeval_apply]
theorem derivative_rename [Fintype τ] (e : τ → ι) (f : MvPolynomial τ ℤ) : dvd_map z v (rename e f) = dvd_map (z ∘ e) (v ∘ e) f := by
  rw [rename_eq_aeval, derivative_chain_rule_height_bounds_and_homogenization]
  simp only [Function.comp_def, aeval_X, derivation_sum_on_variable]
theorem derivative_ring_hom_compatibility {B : Type} [CommRing B] (φ : A →+* B) (f : MvPolynomial ι ℤ) : φ (aeval z f) = aeval (φ ∘ z) f ∧
    φ (dvd_map z v f) = dvd_map (φ ∘ z) (φ ∘ v) f := by
  have : ∀ f : MvPolynomial ι ℤ, φ (aeval z f) = aeval (φ ∘ z) f := comp_aeval_apply z φ.toIntAlgHom
  exact ⟨this f, by simp only [dvd_map, map_sum, map_mul, this, Function.comp_apply]⟩
theorem derivative_formal_composition (𝒟 : ι → MvPolynomial ι ℤ) (f : MvPolynomial ι ℤ) : aeval z (dvd_map X 𝒟 f) = dvd_map z (fun l => aeval z (𝒟 l)) f :=
  (derivative_ring_hom_compatibility (aeval z : MvPolynomial ι ℤ →ₐ[ℤ] A).toRingHom f).2.trans (congrArg (dvd_map · _ f) (funext (aeval_X z)))
theorem derivative_explicit_formula (𝒟 : ι → MvPolynomial ι ℤ) (f : MvPolynomial ι ℤ) : dvd_map X 𝒟 f = ∑ l, 𝒟 l * pderiv l f :=
  Finset.sum_congr rfl fun l _ => congrArg _ (by
    convert aeval_X_left_apply (pderiv l f) <;> exact Subsingleton.elim _ _)
variable {z v : ι → F}
theorem mem_set_monotone (l : Y ≤ Y') : derivative_vanishing_submodule Y' z ≤ derivative_vanishing_submodule Y z := fun _ h f s => h f (s.mono l)
theorem mem_set_precompose [Fintype τ] (h : v ∈ derivative_vanishing_submodule Y z) (e : τ → ι) : v ∘ e ∈ derivative_vanishing_submodule Y (z ∘ e) := fun f s h0 => by
  rw [← derivative_rename]; exact h _ (rank_preserved_under_injective_rename s e) (by rwa [aeval_rename])
end
theorem mem_set_precompose_generalized {γ' ν' : Type} [Fintype γ] [Fintype ν] [Fintype γ'] [Fintype ν'] {Y Y' : ℕ} {κ : γ → F} {κ' : γ' → F}
    {x v : ν' → F} (h : v ∈ param_growth Y' κ' x) (l : Y ≤ Y') (hκ : Set.range κ ⊆ Set.range κ') (e : ν → ν') :
    v ∘ e ∈ param_growth Y κ (x ∘ e) := by
  choose b hb using fun i => hκ ⟨i, rfl⟩
  have := mem_set_precompose (mem_set_monotone l (membership_via_inclusion.1 h)) (Sum.map b e)
  rw [Sum.elim_comp_map, Sum.elim_comp_map, show κ' ∘ b = κ from funext hb] at this
  exact this

theorem indep_decrease {t : σ → F} {X Z : ℕ} (h : Indep t Z) (l : X ≤ Z) : Indep t X := fun f s => h f (theta_function_properties_trace_identities_and_valuation_bounds.mono s l)
theorem indep_precompose_injective {t : σ → F} {X : ℕ} (h : Indep t X) {e : τ → σ} (he : Function.Injective e) : Indep (t ∘ e) X :=
  fun f s h0 => rename_injective e he ((h _ (rank_preserved_under_injective_rename s e) (by rwa [aeval_rename])).trans (map_zero _).symm)
theorem indep_congr_x {t t' : σ → F} {X : ℕ} (h : Indep t X) (e : ∀ i, t' i = t i) : Indep t' X := funext e ▸ h
theorem indep_implies_injective {z : ι → F} {I : σ → ι} {X : ℕ} (h : Indep (z ∘ I) X) (l : 1 ≤ X) : Function.Injective I :=
  fun i j e => X_injective (sub_eq_zero.1 (h _ ((strong_pred_sub i j).mono l) (by simp [e])))
theorem Stab.comp {z : ι → F} {X Z : ℕ} (h : Stab X Z z) (e : τ → ι) : Stab X Z (z ∘ e) := fun σ I => h σ (e ∘ I)
theorem good_tuple_structure_polynomial_representation_and_determinant_solvers.comp [Fintype ι] [Fintype τ] {z : ι → F} {X Y : ℕ} (h : good_tuple_structure_polynomial_representation_and_determinant_solvers X Y z) (e : τ → ι) (l : Fintype.card τ ≤ X) :
    good_tuple_structure_polynomial_representation_and_determinant_solvers X Y (z ∘ e) := ⟨h.tower_one_lower_bound, l, h.le, h.lift_matrix_invariance.comp e⟩
theorem good_tuple_structure_polynomial_representation_and_determinant_solvers.mono [Fintype ι] {z : ι → F} {X Y Y' : ℕ} (h : good_tuple_structure_polynomial_representation_and_determinant_solvers X Y z) (l : iterated_power_tower_bounded_height_finiteness 4 X ≤ Y') (l' : Y' ≤ Y) : good_tuple_structure_polynomial_representation_and_determinant_solvers X Y' z :=
  ⟨h.tower_one_lower_bound, h.card, l, fun σ I a => indep_decrease (h.lift_matrix_invariance σ I a) (approximation_growth_bounds.mono_right_2 40 l')⟩

theorem stab_iff_indep_implication {z : ι → F} {X Z : ℕ} (l : 1 ≤ X)
    (h : ∀ s : Set ι, Indep (z ∘ (Subtype.val : s → ι)) X → Indep (z ∘ (Subtype.val : s → ι)) Z) : Stab X Z z := by
  intro σ I hI
  have inj := indep_implies_injective hI l
  have e : z ∘ (Subtype.val : Set.range I → ι) = (z ∘ I) ∘ (Equiv.ofInjective I inj).symm :=
    funext fun x => congrArg z (Equiv.apply_ofInjective_symm inj x).symm
  have := h (Set.range I) (by rw [e]; exact indep_precompose_injective hI (Equiv.injective _))
  exact indep_congr_x (indep_precompose_injective this (Equiv.ofInjective I inj).injective) fun _ => rfl

theorem lift_matrix_invariance [Fintype ι] (z : ι → F) (a : ℕ) {P : ℕ} (hP : 1 ≤ P) :
    ∃ X, P ≤ X ∧ X ≤ iterated_power_tower_bounded_height_finiteness (a * 2 ^ Fintype.card ι) P ∧ Stab X (iterated_power_tower_bounded_height_finiteness a X) z := by
  classical
  by_contra hn
  obtain ⟨A, mem⟩ : ∃ A : ℕ → Finset (Set ι), ∀ n s, s ∈ A n ↔ Indep (z ∘ (Subtype.val : s → ι)) (iterated_power_tower_bounded_height_finiteness (a * n) P) :=
    ⟨fun n => Finset.univ.filter fun s => Indep (z ∘ (Subtype.val : s → ι)) (iterated_power_tower_bounded_height_finiteness (a * n) P), fun n s => by
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]⟩
  have key : ∀ n ≤ 2 ^ Fintype.card ι + 1, (A n).card + n ≤ 2 ^ Fintype.card ι := fun n => by
    induction n with
    | zero => exact fun _ => (Finset.card_le_univ _).trans_eq Fintype.card_set
    | succ n ih =>
      intro h
      have e : iterated_power_tower_bounded_height_finiteness (a * (n + 1)) P = iterated_power_tower_bounded_height_finiteness a (iterated_power_tower_bounded_height_finiteness (a * n) P) := by rw [approximation_growth_bounds.polynomial_ring_hom_composition, mul_add, mul_one, add_comm]
      have : (A (n + 1)).card < (A n).card := by
        refine Finset.card_lt_card ⟨fun s hs => (mem _ _).2 (indep_decrease ((mem _ _).1 hs) ((approximation_growth_bounds.iterate_extensive _ _).trans e.ge)),
          fun sub => hn ⟨_, approximation_growth_bounds.iterate_extensive (a * n) P, approximation_growth_bounds.iterated_op_monotone (Nat.mul_le_mul_left a (by omega)) P, ?_⟩⟩
        rw [← e]
        exact stab_iff_indep_implication (hP.trans (approximation_growth_bounds.iterate_extensive _ _)) fun s hs => (mem _ _).1 (sub ((mem _ _).2 hs))
      have := ih (by omega)
      omega
  have := key _ le_rfl
  omega

theorem approx_star [Fintype ι] (z : ι → F) (a : ℕ) {P : ℕ} (hP : growth_param_conditions P) (l : Fintype.card ι ≤ P) :
    ∃ X, P ≤ X ∧ X ≤ iterated_power_tower_bounded_height_finiteness ((44 + a) * 2 ^ Fintype.card ι) P ∧ good_tuple_structure_polynomial_representation_and_determinant_solvers X (iterated_power_tower_bounded_height_finiteness (4 + a) X) z := by
  obtain ⟨X, h1, h2, h3⟩ := lift_matrix_invariance z (44 + a) (le_trans (by norm_num) hP)
  exact ⟨X, h1, h2, hP.mono h1, l.trans h1, approximation_growth_bounds.iterated_op_monotone (Nat.le_add_right 4 a) X, by
    rwa [approximation_growth_bounds.polynomial_ring_hom_composition, ← add_assoc]⟩

def option_elim_extend (I : σ → ι) (j : ι) : Option σ → ι := fun o => o.elim j I
structure matrix_inverse_data (X Z : ℕ) (z : ι → F) (I : σ → ι) (P : ι → MvPolynomial (Option σ) ℤ) : Prop where
  ind : Indep (z ∘ I) Z
  sz : ∀ j, theta_function_properties_trace_identities_and_valuation_bounds X (P j)
  root : ∀ j, aeval (z ∘ option_elim_extend I j) (P j) = 0
  sep : ∀ j, aeval (z ∘ option_elim_extend I j) (pderiv none (P j)) ≠ 0
  free : ∀ s, P (I s) = MvPolynomial.X none - MvPolynomial.X (some s)

abbrev U (f : MvPolynomial (Option σ) ℤ) : Polynomial (MvPolynomial σ ℤ) := optionEquivLeft ℤ σ f
theorem aeval_option_eq_eval2_U (x : Option σ → F) (f : MvPolynomial (Option σ) ℤ) : aeval x f = (U f).eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 (x ∘ some)) (x none) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [U, optionEquivLeft_C, Polynomial.eval₂_C, adjoin_aeval_eq, aeval_C, aeval_C]
  | add p q hp hq => rw [U, map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [U, map_mul, map_mul, Polynomial.eval₂_mul, hp]
    cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
theorem U_pderiv_none_eq_derivative (f : MvPolynomial (Option σ) ℤ) : U (pderiv none f) = Polynomial.derivative (U f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [U, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [U, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Polynomial.derivative_mul] at hp ⊢
    rw [hp]
    cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some, mul_comm, add_comm]
theorem coeff_preserves_bound_height_bounds_and_homogenization {f : MvPolynomial (Option σ) ℤ} {D : ℕ} {B : ℝ} (h : integer_matrix_properties f D B) (k : ℕ) : integer_matrix_properties ((U f).coeff k) D B :=
  fun t ρ h1 h2 => by
    rw [← adjoin_aeval_eq, ← Polynomial.coeff_map]
    refine coeff_bound_on_unit_circle_transcendence_valuation_bounds _ (fun V hV => ?_) k
    rw [Polynomial.eval_map]
    exact (congrArg norm (aeval_option_eq_eval2_U (fun o => o.elim V t) f)).symm.trans_le (h _ ρ h1 (Option.rec (hV.trans_le h1) h2))
theorem natDegree_le_bound [Fintype σ] {f : MvPolynomial (Option σ) ℤ} {D : ℕ} {B : ℝ} (h : integer_matrix_properties f D B) : (U f).natDegree ≤ D :=
  ((natDegree_optionEquivLeft _ _).trans_le (degreeOf_le_totalDegree f none)).trans (form_preservation_diophantine.poly_q_is _ f D B h).1

theorem exists_nonindep_polynomial [Fintype σ] [CharZero F] {x : Option σ → F} {X : ℕ} (h : Indep (x ∘ some) X) (hn : ¬ Indep x X) :
    ∃ P, theta_function_properties_trace_identities_and_valuation_bounds (X + X * X) P ∧ aeval x P = 0 ∧ aeval x (pderiv none P) ≠ 0 := by
  classical
  simp only [Indep, not_forall] at hn
  obtain ⟨f, s, h0, f_i_nonzero⟩ := hn
  have e : ∀ k, U ((pderiv none)^[k] f) = Polynomial.derivative^[k] (U f) ∧ integer_matrix_properties ((pderiv none)^[k] f) X (2 ^ (X + k * X)) :=
    fun k => by
      induction k with
      | zero => exact ⟨rfl, by simpa using s⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', U_pderiv_none_eq_derivative, ih.1]
        exact ⟨rfl, ((form_preservation_diophantine.two_pow_le_ack_three _ _ _ _ none).1 ih.2).mono le_rfl (le_of_eq (by ring))⟩
  have top : aeval x ((pderiv none)^[(U f).natDegree] f) ≠ 0 := by
    rw [aeval_option_eq_eval2_U, (e _).1, Polynomial.eq_C_of_natDegree_le_zero ((Polynomial.natDegree_iterate_derivative _ _).trans_eq
      (Nat.sub_self _)), Polynomial.eval₂_C, Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      nsmul_eq_mul, map_mul, map_natCast]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) fun a =>
      Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (optionEquivLeft ℤ σ).injective).2 f_i_nonzero) (h _ (coeff_preserves_bound_height_bounds_and_homogenization s _) a)
  have ex : ∃ k, aeval x ((pderiv none)^[k] f) ≠ 0 := ⟨_, top⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find ex) fun a => Nat.find_spec ex (by rw [a]; exact h0)
  have l := (Nat.find_min' ex top).trans (natDegree_le_bound s)
  refine ⟨_, (e k).2.mono (Nat.le_add_right _ _) (pow_le_pow_right₀ one_le_two (Nat.add_le_add_left
    (Nat.mul_le_mul_right X (by omega)) X)), not_not.1 (Nat.find_min ex (by omega)), ?_⟩
  have := Nat.find_spec ex
  rwa [hk, Function.iterate_succ_apply'] at this

variable [CharZero F] [Fintype ι] {z : ι → F} {X Z : ℕ}

omit [Fintype ι] in
theorem stab_exists_polynomial [Fintype σ] (h : Stab X Z z) (l : 1 ≤ X) {I : σ → ι} (hI : Indep (z ∘ I) X)
    (hm : ∀ j, ¬ Indep (z ∘ option_elim_extend I j) X) : ∃ P, matrix_inverse_data (X + X * X) Z z I P := by
  have : ∀ j, ∃ P, (theta_function_properties_trace_identities_and_valuation_bounds (X + X * X) P ∧ aeval (z ∘ option_elim_extend I j) P = 0 ∧ aeval (z ∘ option_elim_extend I j) (pderiv none P) ≠ 0) ∧
      ∀ s, I s = j → P = MvPolynomial.X none - MvPolynomial.X (some s) := fun j => by
    classical
    by_cases a : ∃ s, I s = j
    · obtain ⟨s, rfl⟩ := a
      exact ⟨_, ⟨(strong_pred_sub none (some s)).mono (by omega), by simp [option_elim_extend], by simp⟩, fun s' e => by rw [indep_implies_injective hI l e]⟩
    · exact (exists_nonindep_polynomial (x := z ∘ option_elim_extend I j) hI (hm j)).imp fun P b => ⟨b, fun s e => absurd ⟨s, e⟩ a⟩
  choose P a b using this
  exact ⟨P, h σ I hI, fun j => (a j).1, fun j => (a j).2.1, fun j => (a j).2.2, fun s => b _ s rfl⟩

omit [CharZero F] in
theorem ext (l : 1 ≤ X) {I : σ → ι} (hI : Indep (z ∘ I) X) : ∃ (n : ℕ) (J : Fin n → ι),
    Indep (z ∘ Sum.elim J I) X ∧ ∀ j, ¬ Indep (z ∘ option_elim_extend (Sum.elim J I) j) X := by
  have extract_witness_from_existential_bounded_field_degree_framework : BddAbove {n | ∃ J : Fin n → ι, Indep (z ∘ Sum.elim J I) X} := ⟨Fintype.card ι, fun n ⟨J, h⟩ => by
    simpa using Fintype.card_le_of_injective _ ((indep_implies_injective h l).comp Sum.inl_injective)⟩
  have ne : 0 ∈ {n | ∃ J : Fin n → ι, Indep (z ∘ Sum.elim J I) X} := ⟨Fin.elim0, by
    convert indep_precompose_injective hI (Equiv.emptySum (Fin 0) σ).injective using 1
    exact funext (Sum.rec (fun i => i.elim0) fun _ => rfl)⟩
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := Nat.sSup_mem ⟨0, ne⟩ extract_witness_from_existential_bounded_field_degree_framework
  refine ⟨_, J, left_kernel_of_one_minus_eps, fun j h => Nat.not_succ_le_self _ (le_csSup extract_witness_from_existential_bounded_field_degree_framework ⟨Fin.cons j J, ?_⟩)⟩
  convert indep_precompose_injective h (e := Sum.elim (Fin.cases none (some ∘ .inl)) (some ∘ .inr))
    (Function.LeftInverse.injective (g := fun o => o.elim (.inl 0) (Sum.map Fin.succ id))
      (Sum.rec (Fin.cases rfl fun _ => rfl) fun _ => rfl)) using 1
  exact funext (Sum.rec (Fin.cases rfl fun _ => rfl) fun _ => rfl)

theorem lifting_decomposition [Fintype γ] (h : Stab X Z z) (l : 1 ≤ X) (l' : X ≤ Z) (c : γ → ι) : ∃ (ρ n : ℕ) (J : Fin ρ → ι)
    (I : Fin n → γ) (P : _) (Q : _), matrix_inverse_data (X + X * X) Z z (Sum.elim J (c ∘ I)) P ∧ matrix_inverse_data (X + X * X) Z (z ∘ c) I Q := by
  obtain ⟨n, I, a, b⟩ := ext (z := z ∘ c) (I := Empty.elim) l fun f _ e => by
    rw [eq_C_of_isEmpty f] at e ⊢
    simpa using e
  obtain ⟨Q, hQ⟩ := stab_exists_polynomial (h.comp c) l (I := I) (indep_congr_x (indep_precompose_injective a Sum.inl_injective) fun _ => rfl) fun j e => b j
    (indep_congr_x (indep_precompose_injective e (Option.map_injective (Equiv.sumEmpty (Fin n) Empty).injective))
      (Option.rec rfl (Sum.rec (fun _ => rfl) fun i => i.elim)))
  obtain ⟨ρ, J, a, b⟩ := ext (z := z) (I := c ∘ I) l (indep_congr_x (indep_decrease hQ.ind l') fun _ => rfl)
  obtain ⟨P, hP⟩ := stab_exists_polynomial h l a b
  exact ⟨ρ, n, J, I, P, Q, hP, hQ⟩

omit [CharZero F] in
theorem rename_shift_derivative_formula [Fintype σ] (v : ι → F) (I : σ → ι) (j : ι) (f : MvPolynomial (Option σ) ℤ) :
    dvd_map z v (rename (option_elim_extend I j) f) = v j * aeval (z ∘ option_elim_extend I j) (pderiv none f) +
      ∑ s, v (I s) * aeval (z ∘ option_elim_extend I j) (pderiv (some s) f) := by
  rw [derivative_rename, dvd_map, Fintype.sum_option]; rfl

omit [CharZero F] in
theorem matrix_inverse_data.is_lift_unique [Fintype σ] {I : σ → ι} {P} (h : matrix_inverse_data X Z z I P) {v : ι → F} (boolean_component_weight : v ∈ derivative_vanishing_submodule X z) (h0 : v ∘ I = 0) : v = 0 :=
  funext fun j => by
    have := boolean_component_weight _ (rank_preserved_under_injective_rename (h.sz j) (option_elim_extend I j)) (by rw [aeval_rename, h.root])
    rw [rename_shift_derivative_formula, Finset.sum_eq_zero fun s _ => mul_eq_zero_of_left (show v (I s) = 0 from congrFun h0 s) _, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_right (h.sep j)

end good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7
