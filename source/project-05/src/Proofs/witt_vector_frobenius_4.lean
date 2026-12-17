module
public import Proofs.diophantine_approximation_3

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.shift_invariance_bounds

namespace witt_frobenius_coefficient_filter
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

def witt_vector_coefficient_power (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : witt_mv_polynomial K n ι :=
  (teichm_ller_lift p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

def frobenius_composed_with_coeff (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem frobenius_coeff_formula_witt_vector_filtration_frobenius {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    frobenius_composed_with_coeff p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

theorem mem_filter_mono {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : witt_mv_polynomial K n ι} (h : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω x) (hxy : x ≤ y) :
    A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω y := mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans hxy

def app_bot {ι : Type} (hn : 0 < n) (l : ι) : tree_node_tree_pullback_submodule fun _ : ι => n := ⟨(l, 0), hn⟩

omit [Fact p.Prime] in
theorem coeff_zero_is_X {ι : Type} (hn : 0 < n) (l : ι) :
    (teichm_ller_lift p (fun _ : ι => n) K l).coeff 0 = (X (app_bot hn l) : witt_mv_polynomial K n ι) := dif_pos hn

theorem ev_coeff_zero_eq_coeff {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (x : tree_truncation_data p ι S) (l : ι) :
    ev K _ x ((teichm_ller_lift p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [coeff_zero_is_X hn, ev_X_eq_coeff]
  rfl

theorem ev_ghost_component {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : tree_truncation_data p ι S) (l : ι) :
    ev K _ x (witt_vector_coefficient_power p K n l) = frobenius_composed_with_coeff p n S (x l) := by
  rw [witt_vector_coefficient_power, map_pow, ev_coeff_zero_eq_coeff hn, frobenius_coeff_formula_witt_vector_filtration_frobenius]

theorem frobenius_poly_in_filter {ι : Type} (hn : 0 < n) (l : ι) : witt_vector_coefficient_power p K n l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [witt_vector_coefficient_power, coeff_zero_is_X hn, X_pow_eq_monomial]
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), dual_vector_sum_formula, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [monomial_weight, app_bot, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

theorem prod_in_filter {ι α : Type} (s : Finset α) (A : α → witt_mv_polynomial K n ι) (d : α → ℝ) (h : ∀ a ∈ s, A a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (d a)) :
    ∏ a ∈ s, A a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem aeval_frobenius_in_filter {ι : Type} (hn : 0 < n) {F : MvPolynomial ι ℤ} {c : ℕ} (hF : F.totalDegree ≤ c) :
    aeval (witt_vector_coefficient_power p K n) F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 c := by
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← Algebra.smul_def]
  refine zsmul_mem (mem_filter_mono (prod_in_filter _ _ (fun l => (a l : ℝ) * 1) fun l _ => pow_mem_valuation_set_graded_ideal_witt_constructions_2 (frobenius_poly_in_filter hn l) _) ?_) _
  have := (le_totalDegree ha).trans hF
  simp only [mul_one]
  exact_mod_cast this

theorem ring_hom_comm_aeval {ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : ι → A) (F : MvPolynomial ι ℤ) :
    f (aeval x F) = aeval (fun l => f (x l)) F := by
  have : f.comp (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] A).toRingHom = (aeval fun l => f (x l) : MvPolynomial ι ℤ →ₐ[ℤ] B).toRingHom :=
    ringHom_ext (fun r => by simp) fun l => by simp
  exact DFunLike.congr_fun this F

theorem witt_map_up_eq_aeval {ι S : Type} [CommRing S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : ι → WittVector p S) (F : MvPolynomial ι ℤ) :
    witt_eval_hom_witt_vector_polynomial_idioms p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) x (up p F) = aeval x F := by
  have : (witt_eval_hom_witt_vector_polynomial_idioms p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) x).comp (MvPolynomial.map (Int.castRingHom _)) =
      (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom :=
    ringHom_ext (fun r => by simp) fun l => by simp [witt_eval_hom_witt_vector_polynomial_idioms]
  exact DFunLike.congr_fun this F

theorem ev_up_poly_eq_aeval {α β S : Type} [CommRing S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] [CharP S p] (hn : 0 < n) (x : tree_truncation_data p (α ⊕ β) S)
    (F : MvPolynomial α ℤ) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (witt_denominator_power p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (β := β) (up p F)) = frobenius_composed_with_coeff p n S (aeval (x ∘ .inl) F) := by
  rw [witt_denominator_power, witt_map_up_eq_aeval, map_pow, frobenius_coeff_formula_witt_vector_filtration_frobenius]
  congr 1
  have h₁ := ring_hom_comm_aeval ((ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : α ⊕ β => n) x).toRingHom.comp WittVector.constantCoeff)
    (fun a => teichm_ller_lift p (fun _ : α ⊕ β => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl a)) F
  have h₂ := ring_hom_comm_aeval (WittVector.constantCoeff (p := p) (R := S)) (x ∘ .inl) F
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  congr 2
  funext a
  exact ev_coeff_zero_eq_coeff hn x _

theorem constant_scaling_membership {ι : Type} {A : witt_mv_polynomial K n ι} {c : ℝ} (t₀ : ℝ) (h : A ∈ weight_eq_submodule p _ K 1 c) :
    A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (fun _ => t₀) (t₀ * c) := by
  refine mem_closed_sublevel_iff.2 fun a ha => le_of_eq ?_
  rw [← mem_valuation_set_iff_val_eq.1 h a ha]
  simp only [dual_vector_sum_formula, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

variable {σ ν ζ φ : Type}

def option_sum_injection (σ ν : Type) (f : Option φ) : Option ζ → independent_pair_structure σ ν φ ⊕ depends_on_finitely_many_coords ζ φ :=
  fun o => o.elim (.inl (.inr (.inl f))) fun w => .inr (.inl (f, w))

theorem option_sum_injection_injective (f : Option φ) : Function.Injective (option_sum_injection σ ν (ζ := ζ) f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [option_sum_injection]

def augmented_poly_construction [Fintype φ] (k : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) : MvPolynomial (independent_pair_structure σ ν φ) ℤ :=
  rename .inl (hom k D) * (count_in_set bi σ none *
    (X (.inl none) * (∏ f : φ, X (.inr (.inl (some f)))) * ∏ f : φ, X (.inr (.inr (f, 0)))))

theorem augmented_poly_factorization [Fintype φ] (k : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) :
    main_polynomial_filtered_submodule_main_theorem k D bi = augmented_poly_construction k D bi * X (.inr (.inl none)) := by
  rw [main_polynomial_filtered_submodule_main_theorem, augmented_poly_construction, fin_to_finsupp_bounded_degree_polynomial_finiteness_3, Fintype.prod_option]
  ring

theorem augmented_poly_degree_bound [Fintype φ] {k : ℕ} {D : MvPolynomial (σ ⊕ ν) ℤ} (bi : Option φ → ν) (h : (hom k D).totalDegree ≤ k) :
    (augmented_poly_construction k D bi).totalDegree ≤ k + 2 + 2 * Fintype.card φ := by
  have prod : ∀ g : φ → independent_pair_structure σ ν φ, (∏ f : φ, (X (g f) : MvPolynomial (independent_pair_structure σ ν φ) ℤ)).totalDegree ≤ Fintype.card φ :=
    fun g => (totalDegree_finset_prod _ _).trans (by simp)
  have h₀ := (totalDegree_rename_le (Sum.inl : _ → independent_pair_structure σ ν φ) (hom k D)).trans h
  have h₁ := prod fun f => .inr (.inl (some f))
  have h₂ := prod fun f => .inr (.inr (f, 0))
  refine (totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add h₀ ((totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X _).le
    ((totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_X _).le h₁)) h₂))))).trans (by omega)

theorem lift_to_away_den [Fintype φ] [DecidableEq φ] (hH : homogenization_properties) {k a : ℕ} {D : MvPolynomial (σ ⊕ ν) ℤ}
    {b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ} {bi : Option φ → ν} (hD : D.totalDegree ≤ k)
    (hb : ∀ f w, (b f w).totalDegree ≤ k) {S : Type} [Field S] [CharP S p] (x : tree_truncation_data p (independent_pair_structure σ ν φ ⊕ depends_on_finitely_many_coords ζ φ) S)
    (h0 : (aeval (x ∘ .inl) (main_polynomial_filtered_submodule_main_theorem k D bi)).coeff 0 ≠ 0)
    (hr : ∀ l, aeval (x ∘ .inl) (main_polynomial_filtered_submodule_main_theorem k D bi) * x (.inr l) = aeval (x ∘ .inl) (auxiliary_polynomial_family k a D b bi l)) :
    ∃ (t : tree_truncation_data p (σ ⊕ ν) S) (y : Option φ → tree_truncation_data p ζ S), (x (.inl (.inl none))).coeff 0 ≠ 0 ∧
      (x (.inl (.inl (some (.inr (bi none)))))).coeff 0 ≠ 0 ∧ (∀ f, (x (.inl (.inr (.inl f)))).coeff 0 ≠ 0) ∧
      (aeval t D).coeff 0 ≠ 0 ∧ (∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l) ∧
      (∀ f w, x (.inr (.inl (f, w))) = x (.inl (.inr (.inl f))) * y f w ∧ aeval t D * y f w = aeval t (b f w)) ∧
      ∀ f, x (.inr (.inr (f, 0))) * x (.inl (.inr (.inr (f, 0)))) * x (.inl (.inl (some (.inr (bi none))))) =
          x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inl (some (.inr (bi (some f)))))) * x (.inl (.inr (.inl none))) ^ a ∧
        x (.inr (.inr (f, 1))) * x (.inl (.inr (.inr (f, 0)))) =
          1 - x (.inl (.inr (.inr (f, 2)))) * x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inr (.inl (some f)))) ^ a := by
  have ne : ∀ {y : WittVector p S}, y.coeff 0 ≠ 0 → y ≠ 0 := fun h e => h (by rw [e, WittVector.zero_coeff])
  have left : ∀ {y z : WittVector p S}, (y * z).coeff 0 ≠ 0 → y.coeff 0 ≠ 0 := fun h =>
    left_ne_zero_of_mul (by rwa [WittVector.mul_coeff_zero] at h)
  have right : ∀ {y z : WittVector p S}, (y * z).coeff 0 ≠ 0 → z.coeff 0 ≠ 0 := fun h =>
    right_ne_zero_of_mul (by rwa [WittVector.mul_coeff_zero] at h)
  have split : ∀ f, aeval (x ∘ .inl) (fin_to_finsupp_bounded_degree_polynomial_finiteness_3 σ ν (Finset.univ : Finset φ)) =
      aeval (x ∘ .inl) (fin_to_finsupp_bounded_degree_polynomial_finiteness_3 σ ν (Finset.univ.erase f)) * x (.inl (.inr (.inr (f, 0)))) := fun f => by
    rw [fin_to_finsupp_bounded_degree_polynomial_finiteness_3, fin_to_finsupp_bounded_degree_polynomial_finiteness_3, ← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    simp only [map_mul, aeval_X, Function.comp]
    ring
  simp only [main_polynomial_filtered_submodule_main_theorem, map_mul, aeval_rename, count_in_set, aeval_X] at h0 hr
  have hm := right (right h0)
  have hm' := hm
  rw [fin_to_finsupp_bounded_degree_polynomial_finiteness_3, map_mul, map_mul, aeval_X] at hm'
  have hN := left (left hm')
  have hβ := left (right h0)
  have hn : ∀ f, (x (.inl (.inr (.inl f)))).coeff 0 ≠ 0 := fun f => by
    have := right (left hm')
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f), map_mul, aeval_X] at this
    exact left this
  obtain ⟨N', hN'⟩ := (WittVector.isUnit_of_coeff_zero_ne_zero _ hN).exists_right_inv
  choose n' hn' using fun f => (WittVector.isUnit_of_coeff_zero_ne_zero _ (hn f)).exists_right_inv
  simp only [Function.comp] at hN' hN hβ
  have ht : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * (N' * x (.inl (.inl (some l)))) := fun l => by
    rw [← mul_assoc, hN', one_mul]
  have hom' : ∀ F : MvPolynomial (σ ⊕ ν) ℤ, F.totalDegree ≤ k → aeval ((x ∘ .inl) ∘ .inl) (hom k F) =
      x (.inl (.inl none)) ^ k * aeval (fun l => N' * x (.inl (.inl (some l)))) F :=
    fun F hF => ((hH _ k).1 F hF).2.2 _ _ _ ht
  have h_derivative_extension := left h0
  refine ⟨fun l => N' * x (.inl (.inl (some l))), fun f w => n' f * x (.inr (.inl (f, w))), hN, hβ, hn,
    right (hom' D hD ▸ h_derivative_extension), ht, fun f w => ⟨by rw [← mul_assoc, hn', one_mul], ?_⟩, fun f => ⟨?_, ?_⟩⟩
  · have h := hr (.inl (f, w))
    simp only [auxiliary_polynomial_family, map_mul, aeval_rename, count_in_set, aeval_X, hom' D hD, hom' _ (hb f w), Function.comp] at h
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero k (ne hN)) (mul_ne_zero (ne hβ) (ne hm))) ?_
    simp only [Function.comp]
    linear_combination n' f * h + x (.inl (.inl none)) ^ k * aeval (fun l => N' * x (.inl (.inl (some l)))) (b f w) *
      x (.inl (.inl (some (.inr (bi none))))) * aeval (x ∘ .inl) (fin_to_finsupp_bounded_degree_polynomial_finiteness_3 σ ν (Finset.univ : Finset φ)) * hn' f
  · have h := hr (.inr (f, 0))
    simp only [auxiliary_polynomial_family, map_mul, map_pow, aeval_rename, count_in_set, aeval_X, if_true, split f, Function.comp] at h
    refine mul_left_cancel₀ (mul_ne_zero (ne h_derivative_extension) (ne (left (split f ▸ hm)))) ?_
    linear_combination h
  · have h := hr (.inr (f, 1))
    simp only [auxiliary_polynomial_family, map_mul, map_pow, map_sub, map_one, aeval_rename, count_in_set, aeval_X, one_ne_zero, if_false, split f,
      Function.comp] at h
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (ne h_derivative_extension) (ne (left (split f ▸ hm)))) (ne hβ)) ?_
    linear_combination h

def bound (c n k : ℕ) : ℕ := n * k * (k + 3 + 2 * c) + 2

theorem main_existence_theorem_witt_frobenius_coefficient_filter (hT : derivation_height_bounds) (hH : homogenization_properties) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] {k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
    (Q₀ : witt_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n σ) (R : Option φ → witt_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n ζ) (hD : D.totalDegree ≤ k)
    (hb : ∀ f w, (b f w).totalDegree ≤ k) (hQ : Q₀ ≠ 0) (h_top_le_preimage : Q₀ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k)
    (hR : ∀ f, R f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ coefficient_identity_mod_p p n D (b f) (bi f) Q₀ (R f)) :
    ∃ P, localization_condition_witt_vector_polynomial_idioms p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (up p (main_polynomial_filtered_submodule_main_theorem k D bi)) (fun l => up p (auxiliary_polynomial_family k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) (bound (Fintype.card φ) n k) P ∧
      ∀ (τ : independent_pair_structure σ ν φ ⊕ depends_on_finitely_many_coords ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ (t₀ * (n * k : ℕ)) := by
  obtain ⟨-, -, -, h_iterated_exp_prop, option_ext_witt_vector⟩ := hT p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n
  choose R' h_radius_bound_5 _ hR' using fun f => option_ext_witt_vector k (R f) hn (hR f).1
  obtain ⟨Q', h_pull_weight_eq, h_q_prime_pos, hQ'⟩ := option_ext_witt_vector k Q₀ hn h_top_le_preimage
  obtain ⟨a, ha⟩ : ∃ a, n * k = a + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hn hk).ne'
  have jordan_decomposition_complex_pullback := fun f : Option φ => h_iterated_exp_prop (option_sum_injection σ ν (ζ := ζ) f) (option_sum_injection_injective f)
  have inj : Function.Injective fun s : Option σ => (.inl (.inl (s.map .inl)) : independent_pair_structure σ ν φ ⊕ depends_on_finitely_many_coords ζ φ) := by
    rintro (_ | s) (_ | s') h <;> simp_all
  have pull_in_weight_sub : ∀ f, pull p _ n (option_sum_injection σ ν f) (R' f) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (n * k : ℕ) := fun f =>
    (jordan_decomposition_complex_pullback f).1 1 _ _ (mem_closed_sublevel_iff.2 fun c hc => (mem_valuation_set_iff_val_eq.1 (h_radius_bound_5 f) c hc).le)
  have sigma_tendsto_at_top : n * k + 2 ≤ bound (Fintype.card φ) n k := by
    rw [bound]
    nlinarith [Nat.zero_le (n * k * (k + 2 + 2 * Fintype.card φ))]
  have val : ∀ (S : Type) [Field S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] [CharP S p] (x : tree_truncation_data p (independent_pair_structure σ ν φ ⊕ depends_on_finitely_many_coords ζ φ) S),
      (witt_eval_hom_witt_vector_polynomial_idioms p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (x ∘ .inl) (up p (main_polynomial_filtered_submodule_main_theorem k D bi))).coeff 0 ≠ 0 →
      (∀ l, witt_eval_hom_witt_vector_polynomial_idioms p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (x ∘ .inl) (up p (main_polynomial_filtered_submodule_main_theorem k D bi)) * x (.inr l) =
        witt_eval_hom_witt_vector_polynomial_idioms p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (x ∘ .inl) (up p (auxiliary_polynomial_family k (n * k) D b bi l))) →
      ∃ (q : S) (r : Option φ → S), frobenius_composed_with_coeff p n S (x (.inl (.inl (some (.inr (bi none)))))) ≠ 0 ∧
        ev _ _ x (pull p _ n (fun s : Option σ => .inl (.inl (s.map .inl))) Q') =
          frobenius_composed_with_coeff p n S (x (.inl (.inl none))) ^ (n * k) * q ∧
        (∀ f, ev _ _ x (pull p _ n (option_sum_injection σ ν f) (R' f)) = frobenius_composed_with_coeff p n S (x (.inl (.inr (.inl f)))) ^ (n * k) * r f ∧
          frobenius_composed_with_coeff p n S (x (.inl (.inl none))) * q = frobenius_composed_with_coeff p n S (x (.inl (.inl (some (.inr (bi f)))))) * r f) ∧
        ∀ f, x (.inr (.inr (f, 0))) * x (.inl (.inr (.inr (f, 0)))) * x (.inl (.inl (some (.inr (bi none))))) =
            x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inl (some (.inr (bi (some f)))))) *
              x (.inl (.inr (.inl none))) ^ (n * k) ∧
          x (.inr (.inr (f, 1))) * x (.inl (.inr (.inr (f, 0)))) = 1 - x (.inl (.inr (.inr (f, 2)))) *
            x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inr (.inl (some f)))) ^ (n * k) := by
    intro S _ _ _ x h0 hr
    simp only [witt_map_up_eq_aeval] at h0 hr
    obtain ⟨t, y, hN, hβ, hn', h_diff_det, ht, hy, h_linear_map_2⟩ := lift_to_away_den hH hD hb x h0 hr
    refine ⟨ev _ _ (fun l => t (.inl l)) Q₀, fun f => ev _ _ (y f) (R f), pow_ne_zero _ hβ, ?_, fun f => ⟨?_, ?_⟩, h_linear_map_2⟩
    · rw [(h_iterated_exp_prop _ inj).2.2.1]
      exact hQ' S _ _ hN fun w => ht (.inl w)
    · rw [(jordan_decomposition_complex_pullback f).2.2.1]
      exact hR' f S _ _ (hn' f) fun w => (hy f w).1
    · rw [(hR f).2 S t (y f) (Ne.isUnit h_diff_det) fun w j _ => congrArg (·.coeff j) (hy f w).2, ht, map_mul, mul_assoc]
      rfl
  refine ⟨pull p _ n (option_sum_injection σ ν none) (R' none), ⟨mem_filter_mono (pull_in_weight_sub none) (Nat.cast_le.2 (by omega)), fun f => ?_, ?_⟩,
    fun τ t₀ h₁ h₂ => (jordan_decomposition_complex_pullback none).1 τ _ _ ?_⟩
  · refine ⟨witt_vector_coefficient_power p _ n (.inl (.inr (.inr (f, 2)))) * witt_vector_coefficient_power p _ n (.inr (.inr (f, 0))) *
      pull p _ n (option_sum_injection σ ν (some f)) (R' (some f)) +
        witt_vector_coefficient_power p _ n (.inr (.inr (f, 1))) * pull p _ n (option_sum_injection σ ν none) (R' none), ?_, ?_⟩
    · have lead_is_unit_of_unipotent_times_block_diagonal : ((n * k : ℕ) : ℝ) + 2 ≤ bound (Fintype.card φ) n k := by exact_mod_cast sigma_tendsto_at_top
      exact add_mem (mem_filter_mono (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (frobenius_poly_in_filter hn _) (frobenius_poly_in_filter         hn _)) (pull_in_weight_sub _)) (by linarith))
        (mem_filter_mono (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (frobenius_poly_in_filter hn _) (pull_in_weight_sub _)) (by linarith))
    · intro S _ _ x h0 hr
      have : CharP S p := charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
      obtain ⟨q, r, hβ, -, hr', h_linear_map_2⟩ := val S x h0 hr
      have hA := congrArg (frobenius_composed_with_coeff p n S) (h_linear_map_2 f).1
      have hμ := congrArg (frobenius_composed_with_coeff p n S) (h_linear_map_2 f).2
      simp only [map_mul, map_pow, map_sub, map_one] at hA hμ
      have hu : ev _ _ x (localized_power p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (β := depends_on_finitely_many_coords ζ φ) (.inr (.inr (f, 0)) : independent_pair_structure σ ν φ)) = _ :=
        ev_ghost_component hn x (.inl (.inr (.inr (f, 0))))
      simp only [map_mul, map_sub, map_add, ev_ghost_component hn, hu, (hr' none).1, (hr' (some f)).1]
      refine mul_left_cancel₀ hβ ?_
      linear_combination (-(frobenius_composed_with_coeff p n S (x (.inl (.inr (.inr (f, 2))))) *
          frobenius_composed_with_coeff p n S (x (.inl (.inr (.inl (some f))))) ^ (n * k) * r (some f))) * hA -
        (frobenius_composed_with_coeff p n S (x (.inl (.inl (some (.inr (bi none)))))) * frobenius_composed_with_coeff p n S (x (.inl (.inr (.inl none)))) ^ (n * k) *
          r none) * hμ +
        (frobenius_composed_with_coeff p n S (x (.inl (.inr (.inr (f, 2))))) * frobenius_composed_with_coeff p n S (x (.inl (.inr (.inr (f, 1))))) *
          frobenius_composed_with_coeff p n S (x (.inl (.inr (.inl (some f))))) ^ (n * k) *
          frobenius_composed_with_coeff p n S (x (.inl (.inr (.inl none)))) ^ (n * k)) * ((hr' (some f)).2 - (hr' none).2)
  · refine ⟨Q', (n * k : ℕ), aeval (witt_vector_coefficient_power p _ n) (augmented_poly_construction k D bi) ^ (n * k) * witt_vector_coefficient_power p _ n (.inl none) ^ a *
      witt_vector_coefficient_power p _ n (.inl (some (.inr (bi none)))), n * k, by omega, h_q_prime_pos hQ, h_pull_weight_eq, Nat.cast_le.2 (by omega), ?_, ?_⟩
    · refine mem_filter_mono (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (aeval_frobenius_in_filter hn (augmented_poly_degree_bound bi ((hH _ k).1 D hD).1)) _)
        (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (frobenius_poly_in_filter hn _) _)) (frobenius_poly_in_filter hn _)) ?_
      have : n * k * (k + 2 + 2 * Fintype.card φ) + a * 1 + 1 ≤ bound (Fintype.card φ) n k := by
        rw [bound]
        nlinarith
      exact_mod_cast this
    · intro S _ _ x h0 hr
      have : CharP S p := charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
      obtain ⟨q, r, -, hq, hr', -⟩ := val S x h0 hr
      have hc : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (x ∘ .inl) (aeval (witt_vector_coefficient_power p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n) (augmented_poly_construction k D bi)) =
          frobenius_composed_with_coeff p n S (aeval (x ∘ .inl) (augmented_poly_construction k D bi)) := by
        rw [ring_hom_comm_aeval (frobenius_composed_with_coeff p n S)]
        refine (ring_hom_comm_aeval (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (x ∘ .inl)).toRingHom _ _).trans ?_
        congr 2
        funext l
        exact ev_ghost_component hn _ l
      rw [map_sub, map_mul, map_mul, map_pow, ev_up_poly_eq_aeval hn, hq, (hr' none).1, (h_iterated_exp_prop _ Sum.inl_injective).2.2.1, map_mul,
        map_mul, map_pow, map_pow, hc, ev_ghost_component hn, ev_ghost_component hn, augmented_poly_factorization, map_mul, map_mul, aeval_X, mul_pow, ha]
      simp only [Function.comp]
      linear_combination (frobenius_composed_with_coeff p n S (aeval (x ∘ .inl) (augmented_poly_construction k D bi)) ^ (a + 1) *
        frobenius_composed_with_coeff p n S (x (.inl (.inr (.inl none)))) ^ (a + 1) * frobenius_composed_with_coeff p n S (x (.inl (.inl none))) ^ a) * (hr' none).2
  · have : τ ∘ option_sum_injection σ ν none = fun _ => t₀ := by
      funext o
      cases o with
      | none => exact h₁
      | some w => exact h₂ w
    rw [this]
    exact constant_scaling_membership t₀ (h_radius_bound_5 none)

end witt_frobenius_coefficient_filter

theorem main_existence_result_wrapper : main_existence_statement_filtered_submodule_main_theorem := fun hT hH _ _ _ φ _ _ _ _ _ n k hn hk =>
  ⟨witt_frobenius_coefficient_filter.bound (Fintype.card φ) n k, fun _ _ D b bi Q₀ R => witt_frobenius_coefficient_filter.main_existence_theorem_witt_frobenius_coefficient_filter hT hH hn hk D b bi Q₀ R⟩

end bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem
