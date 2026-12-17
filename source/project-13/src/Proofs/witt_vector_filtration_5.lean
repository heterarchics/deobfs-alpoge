import Proofs.hensel_lift_witt_vectors

section

noncomputable section
namespace bounded_height_framework.V.graded_valuation_witt_vectors.witt_vector_hensel_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V bounded_height_framework.V.height_bound_assembly
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame witt_vector_truncation_agreement_core_diophantine_approximation)
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial derivation_height_bounds)

section w_section
variable {p : ℕ} [Fact p.Prime]

def filter_ideal_of_ideal {S : Type} [CommRing S] (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) (m : ℕ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (WittVector p S) where
  F γ := { carrier := {a | valuation_weight_filtration.coeff_in_filter_scaled Φ γ m a}
           zero_mem' := valuation_weight_filtration.coeff_in_filter_scaled.zero_2
           add_mem' := fun ha hb => valuation_weight_filtration.coeff_in_filter_scaled.add ha hb
           neg_mem' := fun ha => valuation_weight_filtration.coeff_in_filter_scaled.tag_negate ha }
  one := valuation_weight_filtration.coeff_in_filter_scaled.one_2
  mul := fun ha hb => valuation_weight_filtration.coeff_in_filter_scaled.mul ha hb

theorem filter_ideal_of_ideal_monotone {S : Type} [CommRing S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} (hΦ : Monotone Φ.F) (m : ℕ) :
    Monotone (filter_ideal_of_ideal (p := p) Φ m).F := fun _ _ h _ ha => valuation_weight_filtration.coeff_in_filter_scaled.mono hΦ ha h

end w_section

def graded_ring_from_filtration {σ A : Type} [CommRing A] (𝔉 : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant A) (w : σ → ℕ) (k : ℤ) :
    valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (MvPolynomial σ A) where
  F x := { carrier := {P | ∀ a, P.coeff a ∈ 𝔉.F (x + k * Finsupp.weight w a)}
           zero_mem' := fun a => by simp
           add_mem' := fun hP hQ a => by simpa using add_mem (hP a) (hQ a)
           neg_mem' := fun hP a => by rw [coeff_neg]; exact neg_mem (hP a) }
  one := by
    intro a
    classical
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using 𝔉.one
    · exact zero_mem _
  mul := by
    intro x y P Q hP hQ a
    classical
    rw [coeff_mul]
    refine sum_mem fun b hb => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have := 𝔉.mul (hP b.1) (hQ b.2)
    convert this using 2
    rw [← hb, map_add]; push_cast; ring

theorem graded_valuation_monotone {σ A : Type} [CommRing A] {𝔉 : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant A} (h_hermite_cond : Monotone 𝔉.F) (w : σ → ℕ)
    (k : ℤ) :
    Monotone (graded_ring_from_filtration 𝔉 w k).F := fun _ _ h _ hP a => h_hermite_cond (by linarith) (hP a)

def weighted_degree_witt_vector_hensel_filtration {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  a.support.sup fun k => (a.coeff k).totalDegree + k

section Eval
variable {γ ι B : Type} [CommRing B]

theorem filter_eval_mvpoly_mem (𝔉 : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant B) (h_hermite_cond : Monotone 𝔉.F) {c : γ → B} {x : ι → B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_split_vars_hom c x Q ∈ 𝔉.F Q.totalDegree := by
  rw [eval_split_vars_hom, coe_eval₂Hom, eval₂_eq]
  refine sum_mem fun a ha => ?_
  have boolean_component_weight : ∀ v, Sum.elim c x v ∈ 𝔉.F 1 := fun v => by cases v <;> simp [hc, hx]
  have h1 : (∏ i ∈ a.support, Sum.elim c x i ^ a i) ∈ 𝔉.F (∑ i ∈ a.support, (a i : ℤ)) :=
    valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.finset_prod_x 𝔉 fun i _ => by simpa using valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.pow 𝔉 (boolean_component_weight i) (a i)
  have h2 := 𝔉.mul (valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.int_cast_mem 𝔉 (Q.coeff a)) h1
  refine h_hermite_cond ?_ (by simpa using h2)
  have := le_totalDegree ha
  rw [Finsupp.sum] at this
  exact_mod_cast this

theorem eval_poly_filtration_bound (𝔉 : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant B) (h_hermite_cond : Monotone 𝔉.F) {c : γ → B} {x : ι → B} {Θ : B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (hΘ : Θ ∈ 𝔉.F 1)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    poly_eval_via_split_hom c x Θ a ∈ 𝔉.F (weighted_degree_witt_vector_hensel_filtration a) := by
  rw [poly_eval_via_split_hom, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine sum_mem fun k hk => ?_
  have h := 𝔉.mul (filter_eval_mvpoly_mem 𝔉 h_hermite_cond hc hx (a.coeff k)) (by simpa using valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.pow 𝔉 hΘ k)
  refine h_hermite_cond ?_ h
  have : (a.coeff k).totalDegree + k ≤ weighted_degree_witt_vector_hensel_filtration a :=
    Finset.le_sup (f := fun k => (a.coeff k).totalDegree + k) hk
  exact_mod_cast this

variable {B' : Type} [CommRing B']

theorem aeval_map_eval (g : B →+* B') (c : γ → B) (x : ι → B) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    g (eval_split_vars_hom c x Q) = eval_split_vars_hom (g ∘ c) (g ∘ x) Q := by
  show (g.comp (eval₂Hom (Int.castRingHom B) (Sum.elim c x))) Q = _
  rw [comp_eval₂Hom, RingHom.ext_int (g.comp (Int.castRingHom B)) (Int.castRingHom B')]
  have : (fun i => g (Sum.elim c x i)) = Sum.elim (g ∘ c) (g ∘ x) := funext fun i => by
    cases i <;> rfl
  rw [this]; rfl

theorem map_aeval_poly_commutes (g : B →+* B') (c : γ → B) (x : ι → B) (Θ : B)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    g (poly_eval_via_split_hom c x Θ a) = poly_eval_via_split_hom (g ∘ c) (g ∘ x) (g Θ) a := by
  rw [poly_eval_via_split_hom, Polynomial.hom_eval₂, poly_eval_via_split_hom]
  congr 1
  exact RingHom.ext fun Q => aeval_map_eval g c x Q

theorem eval_poly_congruent_mod_ideal (I : Ideal B) (c : γ → B) {x x' : ι → B} {Θ tiling_type : B}
    (hx : ∀ i, x i - x' i ∈ I)
    (hΘ : Θ - tiling_type ∈ I) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
        poly_eval_via_split_hom c x Θ a - poly_eval_via_split_hom c x' tiling_type a ∈ I := by
  have h1 : (Ideal.Quotient.mk I) ∘ x = (Ideal.Quotient.mk I) ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, map_aeval_poly_commutes, map_aeval_poly_commutes, h1, Ideal.Quotient.eq.2 hΘ]

end Eval

section Weights
variable {p : ℕ} [Fact p.Prime]

def witt_p_weight (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : tree_node_tree_pullback_submodule dep) : ℕ := p ^ v.1.2

theorem sum_equals_finsupp_weight_finsupp_weight_graded_submodule {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (J : grid_index_type fun _ : κ => n) :
    ∑ k, level_weight p J k = Finsupp.weight (witt_p_weight p) J := by
  induction J using Finsupp.induction_linear with
  | zero => simp [level_weight]
  | add a b ha hb => simp only [level_weight, map_add, Finset.sum_add_distrib] at ha hb ⊢; rw [ha, hb]
  | single v k => simp [level_weight, witt_p_weight, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem times_p_eq_weight {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (J : grid_index_type fun _ : ι => n) :
    degree_2 p 1 J * (p : ℝ) ^ n = (Finsupp.weight (witt_p_weight p) J : ℝ) * p := by
  have h := weight_finsupp_identity (p := p) (dep := fun _ : ι => n) (n := n) (fun _ => le_rfl) Finset.univ J
  have h1 : indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset ι) = 1 := funext fun l => by simp [indicator_function_graded_ideal_witt_constructions]
  have h2 : indicator_at_offset p n (Finset.univ : Finset ι) = (witt_p_weight p : tree_node_tree_pullback_submodule (fun _ : ι => n) → ℕ) :=
    funext fun v => by simp [indicator_at_offset, witt_p_weight]
  rw [h1, h2] at h
  linarith

end Weights

section Ideals

def degree_two_or_kappa_ideal (ν κ A : Type) [CommRing A] [Fintype ν] : Ideal (MvPolynomial (ν ⊕ κ) A) where
  carrier := {P | ∀ a ∈ P.support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)}
  zero_mem' := by simp
  add_mem' := fun {P Q} hP hQ a ha => by
    classical
    rcases Finset.mem_union.mp (support_add ha) with h | h
    exacts [hP a h, hQ a h]
  smul_mem' := fun c {P} hP a ha => by
    classical
    rw [smul_eq_mul] at ha
    obtain ⟨d, -, e, he, rfl⟩ := Finset.mem_add.mp (support_mul c P ha)
    rcases hP e he with ⟨k, hk⟩ | h
    · exact .inl ⟨k, by simp only [Finsupp.add_apply]; omega⟩
    · exact .inr (h.trans (Finset.sum_le_sum fun l _ => by simp))

variable {ν κ A : Type} [CommRing A] [Fintype ν]

theorem kappa_variable_in_ideal (k : κ) : (X (.inr k) : MvPolynomial (ν ⊕ κ) A) ∈ degree_two_or_kappa_ideal ν κ A := by
  intro a ha
  classical
  rw [mem_support_iff, coeff_X'] at ha
  split_ifs at ha with h
  · subst h; exact .inl ⟨k, by simp⟩
  · exact absurd rfl ha

theorem square_of_variable_in_ideal (u : ν) : (X (.inl u) : MvPolynomial (ν ⊕ κ) A) ^ 2 ∈ degree_two_or_kappa_ideal ν
    κ A := by
  intro a ha
  classical
  rw [X_pow_eq_monomial, mem_support_iff, coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    refine .inr ?_
    calc 2 = (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl u) := by simp
      _ ≤ ∑ l, (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l) :=
        Finset.single_le_sum (f := fun l => (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  · exact absurd rfl ha

theorem eval_mvpoly_congruent_mod_ideal {γ ι B : Type} [CommRing B] (I : Ideal B) (c : γ → B) {x x' : ι → B}
    (hx : ∀ i, x i - x' i ∈ I) (Q : MvPolynomial (γ ⊕ ι) ℤ) : eval_split_vars_hom c x Q - eval_split_vars_hom c x' Q ∈ I := by
  have h1 : (Ideal.Quotient.mk I) ∘ x = (Ideal.Quotient.mk I) ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, aeval_map_eval, aeval_map_eval, h1]

theorem taylor_remainder_in_ideal_witt_vector_hensel_filtration {γ : Type} (u : ν) (c : γ → MvPolynomial (ν ⊕ κ) A) {ι : Type}
    (x : ι → MvPolynomial (ν ⊕ κ) A) (Θ : MvPolynomial (ν ⊕ κ) A)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    poly_eval_via_split_hom c x (Θ + X (.inl u)) a - poly_eval_via_split_hom c x Θ a - poly_eval_via_split_hom c x Θ
        (Polynomial.derivative a) * X (.inl u) ∈
      degree_two_or_kappa_ideal ν κ A := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hy : (Ideal.Quotient.mk (degree_two_or_kappa_ideal ν κ A) (X (.inl u))) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact square_of_variable_in_ideal u
  rw [map_sub, map_sub, map_mul, map_aeval_poly_commutes, map_aeval_poly_commutes, map_aeval_poly_commutes, map_add]
  simp only [poly_eval_via_split_hom, ← Polynomial.eval_map]
  rw [Polynomial.eval_add_of_sq_eq_zero _ _ _ hy, Polynomial.derivative_map]
  ring

def filter_level_ideal {R : Type} [CommRing R] (𝔉 : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant R) (htop : ∀ a, a ∈ 𝔉.F 0) (x : ℤ) : Ideal R where
  carrier := 𝔉.F x
  zero_mem' := zero_mem _
  add_mem' := add_mem
  smul_mem' := fun c a ha => by simpa using 𝔉.mul (htop c) ha

end Ideals

section section_name_20
variable {σ A : Type} [CommRing A] {𝔉 : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant A}

theorem mem_filtration_iff_coeff (w : σ → ℕ) (k x : ℤ) (P : MvPolynomial σ A) :
    P ∈ (graded_ring_from_filtration 𝔉 w k).F x ↔ ∀ a, P.coeff a ∈ 𝔉.F (x + k * Finsupp.weight w a) := Iff.rfl

theorem constant_in_filtered_subring (w : σ → ℕ) (k : ℤ) {z : A} {x : ℤ} (hz : z ∈ 𝔉.F x) :
    (C z : MvPolynomial σ A) ∈ (graded_ring_from_filtration 𝔉 w k).F x := by
  rw [mem_filtration_iff_coeff]
  intro a
  classical
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hz
  · exact zero_mem _

theorem variable_in_filtered_subring_zero (h_hermite_cond : Monotone 𝔉.F) (w : σ → ℕ) {k : ℤ} (hk : 0 ≤ k) (v : σ) :
    (X v : MvPolynomial σ A) ∈ (graded_ring_from_filtration 𝔉 w k).F 0 := by
  rw [mem_filtration_iff_coeff]
  intro a
  classical
  rw [coeff_X']
  split_ifs with h
  · exact h_hermite_cond (by rw [zero_add]; exact mul_nonneg hk (Nat.cast_nonneg _)) 𝔉.one
  · exact zero_mem _

end section_name_20

section spec_map_vanishing
variable {γ Φ B : Type} {s : ℕ} (𝓜 : auxiliary_structure_system_frame γ s Φ B)

def degree_bound_witt_vector_hensel_filtration : ℕ :=
  max (1 + max (weighted_degree_witt_vector_hensel_filtration 𝓜.W) (weighted_degree_witt_vector_hensel_filtration (Polynomial.derivative 𝓜.W))) (2 + 𝓜.dl.totalDegree)

def evaluation_bound_witt_vector_hensel_filtration [Fintype Φ] : ℕ :=
  Finset.univ.sup (fun f => weighted_degree_witt_vector_hensel_filtration (𝓜.el f)) + 2 + 2 * degree_bound_witt_vector_hensel_filtration 𝓜

variable {S : Type} [CommRing S]

def taylor_correction_polynomial (c : γ → S) (T : Fin s → S) (Θ pointwise_eq_of_family_eq : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C pointwise_eq_of_family_eq * (poly_eval_via_split_hom (C ∘ c) (fun i => C (T i) + X (.inr i)) (C Θ + X (.inl ())) 𝓜.W -
    poly_eval_via_split_hom (C ∘ c) (C ∘ T) (C Θ) 𝓜.W - poly_eval_via_split_hom (C ∘ c) (C ∘ T) (C Θ)
        (Polynomial.derivative 𝓜.W) * X (.inl ()))

def linear_correction_polynomial (c : γ → S) (T : Fin s → S) (vb : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C vb * (eval_split_vars_hom (C ∘ c) (fun i => C (T i) + X (.inr i)) 𝓜.dl - eval_split_vars_hom (C ∘ c) (C ∘ T) 𝓜.dl) *
      (C vb + X (.inl ()))

def density_x (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S) (η η' : S) (f : Φ) : S :=
  v (𝓜.inv f) * (poly_eval_via_split_hom c (fun i => T i + ε i) (Θ + η) (𝓜.el f) * (vb + η') - poly_eval_via_split_hom c T Θ
      (𝓜.el f) * vb)

theorem witness_polynomial_membership (c : γ → S) (T : Fin s → S) (Θ pointwise_eq_of_family_eq : S) :
    taylor_correction_polynomial 𝓜 c T Θ pointwise_eq_of_family_eq ∈ degree_two_or_kappa_ideal Unit (Fin s) S := by
  have h1 := eval_poly_congruent_mod_ideal (degree_two_or_kappa_ideal Unit (Fin s) S) (C ∘ c) (x := fun i => C (T i) + X (.inr i))
    (x' := C ∘ T) (Θ := C Θ + X (.inl ())) (tiling_type := C Θ + X (.inl ()))
    (fun i => by simpa using kappa_variable_in_ideal (ν := Unit) (A := S) i) (by simp) 𝓜.W
  have h2 := taylor_remainder_in_ideal_witt_vector_hensel_filtration (κ := Fin s) () (C ∘ c) (C ∘ T) (C Θ) 𝓜.W
  have := Ideal.mul_mem_left _ (-C pointwise_eq_of_family_eq) (add_mem h1 h2)
  rw [taylor_correction_polynomial]
  convert this using 2
  ring

theorem linear_correction_in_ideal (c : γ → S) (T : Fin s → S) (vb : S) :
    linear_correction_polynomial 𝓜 c T vb ∈ degree_two_or_kappa_ideal Unit (Fin s) S := by
  have h := eval_mvpoly_congruent_mod_ideal (degree_two_or_kappa_ideal Unit (Fin s) S) (C ∘ c) (x := fun i => C (T i) + X (.inr i))
      (x' := C ∘ T)
    (fun i => by simpa using kappa_variable_in_ideal (ν := Unit) (A := S) i) 𝓜.dl
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h)

section diophantine_approximation_main_results
variable (𝔉 : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) (h_hermite_cond : Monotone 𝔉.F) {c : γ → S} {T : Fin s → S}
  (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1)
include h_hermite_cond hc hT

theorem taylor_correction_filtration_bound {Θ pointwise_eq_of_family_eq : S} (hΘ : Θ ∈ 𝔉.F 1) (h_valuation_bound_5 : pointwise_eq_of_family_eq ∈ 𝔉.F 1) :
    taylor_correction_polynomial 𝓜 c T Θ pointwise_eq_of_family_eq ∈ (graded_ring_from_filtration 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0).F (degree_bound_witt_vector_hensel_filtration 𝓜) := by
  set 𝔊 := graded_ring_from_filtration 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0
  have hm : Monotone 𝔊.F := graded_valuation_monotone h_hermite_cond _ _
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
    fun v => hm zero_le_one (variable_in_filtered_subring_zero h_hermite_cond _ le_rfl v)
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
      fun h => constant_in_filtered_subring _ _ h
  have hc' : ∀ g, (C ∘ c) g ∈ 𝔊.F 1 := fun g => hC (hc g)
  have h1 := eval_poly_filtration_bound 𝔊 hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i)))
      (add_mem (hC hΘ) (hX (.inl ()))) 𝓜.W
  have h2 := eval_poly_filtration_bound 𝔊 hm hc' (fun i => hC (hT i)) (hC hΘ) 𝓜.W
  have h3 := 𝔊.mul (eval_poly_filtration_bound 𝔊 hm hc' (fun i => hC (hT i)) (hC hΘ) (Polynomial.derivative 𝓜.W))
    (variable_in_filtered_subring_zero h_hermite_cond _ le_rfl (.inl ()))
  have h4 := sub_mem (sub_mem (hm (le_max_left (weighted_degree_witt_vector_hensel_filtration 𝓜.W : ℤ)
      (weighted_degree_witt_vector_hensel_filtration (Polynomial.derivative 𝓜.W))) h1)
    (hm (le_max_left (weighted_degree_witt_vector_hensel_filtration 𝓜.W : ℤ) (weighted_degree_witt_vector_hensel_filtration (Polynomial.derivative 𝓜.W))) h2))
    (hm (by simp) h3)
  have h5 := 𝔊.mul (neg_mem (hC h_valuation_bound_5)) h4
  rw [taylor_correction_polynomial]
  refine hm ?_ h5
  simp only [degree_bound_witt_vector_hensel_filtration]; push_cast; omega

theorem linear_correction_filtration_bound {vb : S} (hvb : vb ∈ 𝔉.F 1) :
    linear_correction_polynomial 𝓜 c T vb ∈ (graded_ring_from_filtration 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0).F (degree_bound_witt_vector_hensel_filtration 𝓜) := by
  set 𝔊 := graded_ring_from_filtration 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0
  have hm : Monotone 𝔊.F := graded_valuation_monotone h_hermite_cond _ _
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
    fun v => hm zero_le_one (variable_in_filtered_subring_zero h_hermite_cond _ le_rfl v)
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
      fun h => constant_in_filtered_subring _ _ h
  have hc' : ∀ g, (C ∘ c) g ∈ 𝔊.F 1 := fun g => hC (hc g)
  have h1 := filter_eval_mvpoly_mem 𝔊 hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i))) 𝓜.dl
  have h2 := filter_eval_mvpoly_mem 𝔊 hm hc' (fun i => hC (hT i)) 𝓜.dl
  have h5 := 𝔊.mul (𝔊.mul (neg_mem (hC hvb)) (sub_mem h1 h2)) (add_mem (hC hvb) (hX (.inl ())))
  rw [linear_correction_polynomial]
  refine hm ?_ h5
  simp only [degree_bound_witt_vector_hensel_filtration]; push_cast; omega

theorem valuation_difference_filtration_bound {Θ vb : S} {v : Φ → S} {ε : Fin s → S} {η η' : S} (hΘ : Θ ∈ 𝔉.F 1)
    (hvb : vb ∈ 𝔉.F 1)
    (boolean_component_weight : ∀ f, v f ∈ 𝔉.F 1) (hε : ∀ i, ε i ∈ 𝔉.F 0) (hη : η ∈ 𝔉.F 0) (eta_bound : η' ∈ 𝔉.F 0) (f : Φ) :
    density_x 𝓜 c T Θ vb v ε η η' f ∈ 𝔉.F (1 + (weighted_degree_witt_vector_hensel_filtration (𝓜.el f) + 1)) := by
  have h1 := eval_poly_filtration_bound 𝔉 h_hermite_cond hc (fun i => add_mem (hT i) (h_hermite_cond zero_le_one (hε i)))
    (add_mem hΘ (h_hermite_cond zero_le_one hη)) (𝓜.el f)
  have h2 := 𝔉.mul h1 (add_mem hvb (h_hermite_cond zero_le_one eta_bound))
  have h3 := 𝔉.mul (eval_poly_filtration_bound 𝔉 h_hermite_cond hc hT hΘ (𝓜.el f)) hvb
  exact 𝔉.mul (boolean_component_weight _) (sub_mem h2 h3)

end diophantine_approximation_main_results

theorem valuation_difference_in_ideal (I : Ideal S) (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S)
    {ε : Fin s → S} {η η' : S}
    (hε : ∀ i, ε i ∈ I) (hη : η ∈ I) (eta_bound : η' ∈ I) (f : Φ) : density_x 𝓜 c T Θ vb v ε η η' f ∈ I := by
  have hX := eval_poly_congruent_mod_ideal I c (x := fun i => T i + ε i) (x' := T) (Θ := Θ + η) (tiling_type := Θ)
    (fun i => by simpa using hε i) (by simpa using hη) (𝓜.el f)
  have : density_x 𝓜 c T Θ vb v ε η η' f = v (𝓜.inv f) *
      ((poly_eval_via_split_hom c (fun i => T i + ε i) (Θ + η) (𝓜.el f) -
      poly_eval_via_split_hom c T Θ (𝓜.el f)) * (vb + η') + poly_eval_via_split_hom c T Θ (𝓜.el f) * η') := by rw [density_x]; ring
  rw [this]
  exact I.mul_mem_left _ (add_mem (I.mul_mem_right _ hX) (I.mul_mem_left _ eta_bound))

variable {S' : Type} [CommRing S']

theorem valuation_difference_commutes_with_ring_hom (g : S →+* S') (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S)
    (η η' : S)
    (f : Φ) : g (density_x 𝓜 c T Θ vb v ε η η' f) =
      density_x 𝓜 (g ∘ c) (g ∘ T) (g Θ) (g vb) (g ∘ v) (g ∘ ε) (g η) (g η') f := by
  simp only [density_x, map_mul, map_sub, map_add, map_aeval_poly_commutes, Function.comp_def]

theorem eval2hom_witt_polynomial_w (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (Θ pointwise_eq_of_family_eq : S) :
    eval₂Hom g y (taylor_correction_polynomial 𝓜 c T Θ pointwise_eq_of_family_eq) =
        -g pointwise_eq_of_family_eq * (poly_eval_via_split_hom (g ∘ c) (fun i => g (T i) + y (.inr i))
      (g Θ + y (.inl ())) 𝓜.W - poly_eval_via_split_hom (g ∘ c) (g ∘ T) (g Θ) 𝓜.W -
      poly_eval_via_split_hom (g ∘ c) (g ∘ T) (g Θ) (Polynomial.derivative 𝓜.W) * y (.inl ())) := by
  simp only [taylor_correction_polynomial, map_mul, map_neg, map_sub, map_add, map_aeval_poly_commutes, Function.comp_def,
      eval₂Hom_C,
    eval₂Hom_X']

theorem eval2hom_witt_decomposition_dl (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (vb : S) :
    eval₂Hom g y (linear_correction_polynomial 𝓜 c T vb) =
        -g vb * (eval_split_vars_hom (g ∘ c) (fun i => g (T i) + y (.inr i)) 𝓜.dl -
      eval_split_vars_hom (g ∘ c) (g ∘ T) 𝓜.dl) * (g vb + y (.inl ())) := by
  simp only [linear_correction_polynomial, map_mul, map_neg, map_sub, map_add, aeval_map_eval, Function.comp_def,
      eval₂Hom_C,
    eval₂Hom_X']

end spec_map_vanishing

section Point
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : auxiliary_structure_system_frame γ s Φ B)

theorem equiv_truncate_iff {A : Type} [CommRing A] (m : ℕ) (a b : WittVector p A) :
    witt_vector_truncation_agreement_core_diophantine_approximation (m + 1) a b ↔ WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b := by
  rw [valuation_weight_filtration.witt_truncate_eq_iff]
  exact ⟨fun h j hj => h j (Nat.lt_succ_of_le hj), fun h j hj => h j (Nat.le_of_lt_succ hj)⟩

theorem witt_hensel_lift_existence (lift : hensel_lift_polynomial) {A : Type} [CommRing A] [CharP A p] (m : ℕ)
    {c : γ → WittVector p A}
    {T ε : Fin s → WittVector p A} {Θ η η' : WittVector p A} {v : Φ → WittVector p A} (b e : Φ)
    (hP : unit_solution_condition 𝓜 c T Θ v) (hinv : ∀ f, v f * v (𝓜.inv f) = 1) (hb : v b * eval_split_vars_hom c T 𝓜.dl = 1)
    (he : v e * poly_eval_via_split_hom c T Θ (Polynomial.derivative 𝓜.W) = 1)
    (h_house_sum_bound : ∀ i, IsNilpotent ((ε i).coeff 0)) (h_eta_nonneg_2 : IsNilpotent (η.coeff 0))
    (hη : WittVector.truncate (m + 1) η =
        WittVector.truncate (m + 1) (-v e * (poly_eval_via_split_hom c (fun i => T i + ε i)
      (Θ + η) 𝓜.W - poly_eval_via_split_hom c T Θ 𝓜.W - poly_eval_via_split_hom c T Θ (Polynomial.derivative 𝓜.W) * η)))
    (eta_bound : WittVector.truncate (m + 1) η' = WittVector.truncate (m + 1)
      (-v b * (eval_split_vars_hom c (fun i => T i + ε i) 𝓜.dl - eval_split_vars_hom c T 𝓜.dl) * (v b + η'))) :
    ∃ (tiling_type : WittVector p A) (v' : Φ → WittVector p A), unit_solution_condition 𝓜 c (T + ε) tiling_type v' ∧
      ∀ f, witt_vector_truncation_agreement_core_diophantine_approximation (m + 1) (v' f) (v f * (1 + density_x 𝓜 c T Θ (v b) v ε η η' f)) := by
  set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
  set x : Fin s → WittVector p A := fun i => T i + ε i with hx
  have cc : ∀ w : WittVector p A, WittVector.constantCoeff w = w.coeff 0 := fun _ => rfl
  have h0 : ∀ i, WittVector.constantCoeff (x i) - WittVector.constantCoeff (T i) ∈ nilradical A :=
      fun i => by
    rw [hx, map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 (h_house_sum_bound i)
  have h_cast_nonneg_2 : WittVector.constantCoeff (Θ + η) - WittVector.constantCoeff Θ ∈ nilradical A := by
    rw [map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 h_eta_nonneg_2
  have h_is_unit : IsUnit (WittVector.constantCoeff (eval_split_vars_hom c x 𝓜.dl)) := by
    have h := eval_mvpoly_congruent_mod_ideal (nilradical A) (WittVector.constantCoeff ∘ c)
        (x := WittVector.constantCoeff ∘ x)
      (x' := WittVector.constantCoeff ∘ T) h0 𝓜.dl
    rw [← aeval_map_eval, ← aeval_map_eval] at h
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hP.1.map WittVector.constantCoeff)
        (Commute.all _ _)
    rwa [add_sub_cancel] at this
  have hD : witt_vector_truncation_agreement_core_diophantine_approximation (m + 1) ((Polynomial.C (eval_split_vars_hom c x 𝓜.dl) * Polynomial.X - 1).eval
      (v b + η')) 0 := by
    rw [equiv_truncate_iff]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, map_sub, map_mul, map_one, map_zero, map_add]
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hb'
    simp only [map_mul, map_neg, map_sub, map_add] at eta_bound
    linear_combination (tr (eval_split_vars_hom c T 𝓜.dl)) * eta_bound +
      (1 - (tr (eval_split_vars_hom c x 𝓜.dl) - tr (eval_split_vars_hom c T 𝓜.dl)) * (tr (v b) + tr η')) * hb'
  have h_dual_deriv : IsUnit (((Polynomial.derivative
      (Polynomial.C (eval_split_vars_hom c x 𝓜.dl) * Polynomial.X - 1)).eval
      (v b + η')).coeff 0) := by
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul,
      Polynomial.derivative_X, mul_one, zero_add, Polynomial.derivative_one, sub_zero,
          Polynomial.eval_C]
    exact h_is_unit
  obtain ⟨d, hd, h_log_bound_14⟩ := lift p A (m + 1) _ _ (Nat.succ_pos m) hD h_dual_deriv
  have moller_column_decomposition : eval_split_vars_hom c x 𝓜.dl * d = 1 := by
    simpa [sub_eq_zero] using hd
  have hW : witt_vector_truncation_agreement_core_diophantine_approximation (m + 1) ((𝓜.W.map (eval_split_vars_hom c x)).eval (Θ + η)) 0 := by
    rw [equiv_truncate_iff, Polynomial.eval_map, map_zero]
    change tr (poly_eval_via_split_hom c x (Θ + η) 𝓜.W) = 0
    have h_w_nonneg := congrArg tr hP.2.1
    have coroot_commutes_with_other_e := congrArg tr he
    simp only [map_mul, map_one, map_zero] at h_w_nonneg coroot_commutes_with_other_e
    simp only [map_mul, map_neg, map_sub] at hη
    linear_combination (tr (poly_eval_via_split_hom c T Θ (Polynomial.derivative 𝓜.W))) * hη -
      (tr (poly_eval_via_split_hom c x (Θ + η) 𝓜.W)) * coroot_commutes_with_other_e +
      (tr (v e) * tr (poly_eval_via_split_hom c T Θ (Polynomial.derivative 𝓜.W))) * h_w_nonneg +
      (tr (poly_eval_via_split_hom c T Θ (Polynomial.derivative 𝓜.W)) * tr η) * coroot_commutes_with_other_e
  have h_unique : IsUnit (((Polynomial.derivative (𝓜.W.map (eval_split_vars_hom c x))).eval (Θ + η)).coeff 0) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    change IsUnit (WittVector.constantCoeff (poly_eval_via_split_hom c x (Θ + η) (Polynomial.derivative 𝓜.W)))
    have h := eval_poly_congruent_mod_ideal (nilradical A) (WittVector.constantCoeff ∘ c)
        (x := WittVector.constantCoeff ∘ x)
      (x' := WittVector.constantCoeff ∘ T) h0 h_cast_nonneg_2 (Polynomial.derivative 𝓜.W)
    rw [← map_aeval_poly_commutes, ← map_aeval_poly_commutes] at h
    have hu : IsUnit (poly_eval_via_split_hom c T Θ (Polynomial.derivative 𝓜.W)) :=
        IsUnit.of_mul_eq_one_right (v e) he
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hu.map WittVector.constantCoeff)
        (Commute.all _ _)
    rwa [add_sub_cancel] at this
  obtain ⟨tiling_type, coeff_zero_eq_3, h_lift_result⟩ := lift p A (m + 1) _ _ (Nat.succ_pos m) hW h_unique
  rw [Polynomial.eval_map] at coeff_zero_eq_3
  refine ⟨tiling_type, fun f => d * poly_eval_via_split_hom c x tiling_type (𝓜.el f), ⟨IsUnit.of_mul_eq_one d moller_column_decomposition, coeff_zero_eq_3, fun f => ?_⟩,
      fun f => ?_⟩
  · change eval_split_vars_hom c x 𝓜.dl * (d * poly_eval_via_split_hom c x tiling_type (𝓜.el f)) = poly_eval_via_split_hom c x tiling_type (𝓜.el f)
    rw [← mul_assoc, moller_column_decomposition, one_mul]
  · rw [equiv_truncate_iff] at h_log_bound_14 h_lift_result ⊢
    have slope_eq_lambda : tr (poly_eval_via_split_hom c x tiling_type (𝓜.el f)) = tr (poly_eval_via_split_hom c x (Θ + η) (𝓜.el f)) := by
      rw [map_aeval_poly_commutes, map_aeval_poly_commutes, h_lift_result]
    have hinv' := congrArg tr (hinv f)
    have hPf := congrArg tr (hP.2.2 f)
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hinv' hPf hb'
    rw [map_mul, h_log_bound_14, slope_eq_lambda]
    simp only [density_x, ← hx, map_mul, map_add, map_sub, map_one]
    linear_combination (-(tr (poly_eval_via_split_hom c x (Θ + η) (𝓜.el f)) * (tr (v b) + tr η')) +
      tr (poly_eval_via_split_hom c T Θ (𝓜.el f)) * tr (v b)) * hinv' + (-tr (v b)) * hPf + tr (v f) * hb'

end Point

section Weight
variable {p : ℕ} [Fact p.Prime]

def neg_p_valuation_filtered (p : ℕ) (S : Type) [CommRing S] (κ : Type) (n : ℕ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound S fun _ : κ => n) :=
  valuation_weight_filtration.weight_filtration_valuation_weight_filtration S fun v => -(witt_p_weight p v : ℤ)

theorem poly_in_filtration_level_zero {S κ : Type} [CommRing S] {n : ℕ} (P : computable_with_exp_bound S fun _ : κ => n) :
    P ∈ (neg_p_valuation_filtered p S κ n).F 0 := by
  have := (valuation_weight_filtration.weight_filtration_neg_iff (R := S) (w := witt_p_weight p) (s := 0) (P := P)).2 fun a _ =>
      Nat.zero_le _
  simpa [neg_p_valuation_filtered] using this

theorem poly_in_filtration_level_neg_p_pow {S κ : Type} [CommRing S] [Fintype κ] [DecidableEq κ] {m j : ℕ}
    {P : computable_with_exp_bound S fun _ : κ => m + 1} (h : P ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => m + 1) S 1 ((p : ℝ) ^ j / p ^ m)) :
    P ∈ (neg_p_valuation_filtered p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have hw : valuation_weight_filtration.mv_polynomial_weight_lower_bound (witt_p_weight p) (p ^ j) P := fun a ha => by
    have h1 : (p : ℝ) ^ j / p ^ m ≤ degree_2 p 1 a :=
        ((mem_restrictSupport_iff _).1 h) (Finset.mem_coe.2 ha)
    have h2 := times_p_eq_weight (p := p) a
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have key : (p : ℝ) ^ j / p ^ m * p ^ (m + 1) = p ^ j * p := by field_simp; ring
    have h3 : (p : ℝ) ^ j * p ≤ (Finsupp.weight (witt_p_weight p) a : ℝ) * p := by
      rw [← key, ← h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    exact_mod_cast le_of_mul_le_mul_right h3 hp
  have := (valuation_weight_filtration.weight_filtration_neg_iff (R := S) (w := witt_p_weight p) (s := p ^ j)).2 hw
  simpa [neg_p_valuation_filtered] using this

theorem teichmuller_coeff_in_filtration {S κ : Type} [CommRing S] {m j : ℕ} (i : κ) (hj : j ≤ m) :
    (teichm_ller_lift p (fun _ : κ => m + 1) S i).coeff j ∈ (neg_p_valuation_filtered p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have h : (teichm_ller_lift p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [teichm_ller_lift, hj]
  rw [h]
  have := valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := S) (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => -(witt_p_weight p v : ℤ))
      ⟨(i, j), Nat.lt_succ_of_le hj⟩
  simpa [witt_p_weight, neg_p_valuation_filtered] using this

theorem teichmuller_map_truncate_eq {S A κ : Type} [CommRing S] [CommRing A] {m : ℕ} (g : S →+* A)
    (ε : κ → WittVector p A) (i : κ) :
    WittVector.truncate (m + 1) (WittVector.map
        (eval₂Hom g fun x : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (ε x.1.1).coeff x.1.2)
      (teichm_ller_lift p (fun _ : κ => m + 1) S i)) = WittVector.truncate (m + 1) (ε i) := by
  refine valuation_weight_filtration.witt_truncate_eq_iff.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  have h : (teichm_ller_lift p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [teichm_ller_lift, hj]
  rw [h]
  exact eval₂Hom_X' _ _ _

theorem coeff_is_nilpotent_from_vanishing {A κ K : Type} [CommRing A] [Field K] [Algebra K A] [Fintype κ]
    [DecidableEq κ]
    {m t : ℕ} (ε : tree_lift_data p κ A) (hε : ∀ J : grid_index_type fun _ : κ => m + 1, (t : ℝ) ≤ degree_2 p 1 J →
        ev K _ ε (monomial J 1) = 0)
    (x : tree_node_tree_pullback_submodule (fun _ : κ => m + 1)) : IsNilpotent ((ε x.1.1).coeff x.1.2) := by
  refine ⟨t * p ^ (m + 1), ?_⟩
  have total_coeff_degree : (t : ℝ) ≤ degree_2 p 1 (Finsupp.single x (t * p ^ (m + 1))) := by
    have h2 := times_p_eq_weight (p := p) (Finsupp.single x (t * p ^ (m + 1)))
    have hw : Finsupp.weight (witt_p_weight p) (Finsupp.single x (t * p ^ (m + 1))) =
        t * p ^ (m + 1) * p ^ x.1.2 := by
      rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [witt_p_weight, smul_eq_mul]
    rw [hw] at h2
    push_cast at h2
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have hpn : (0 : ℝ) < (p : ℝ) ^ (m + 1) := by positivity
    have pairing_eval : degree_2 p 1 (Finsupp.single x (t * p ^ (m + 1))) = t * ((p : ℝ) ^ x.1.2 * p) := by
      apply mul_right_cancel₀ hpn.ne'
      rw [h2]; ring
    rw [pairing_eval]
    exact le_mul_of_one_le_right (Nat.cast_nonneg t)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1) hp1)
  have h0 := hε _ total_coeff_degree
  simp only [ev, aeval_monomial, map_one, one_mul] at h0
  rwa [Finsupp.prod_single_index (by simp)] at h0

end Weight

end bounded_height_framework.V.graded_valuation_witt_vectors.witt_vector_hensel_filtration
