module
public import Proofs.witt_vector_approximation_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.graded_valuation_witt_vectors.witt_vector_hensel_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V bounded_height_framework.V.height_bound_assembly
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence monic_kernel_generator_structure)
open bounded_height_framework.height_bound_implications.is_fixed (witt_mv_polynomial hypotheses)

section w_section
variable {p : ℕ} [Fact p.Prime]

def filter_ideal_of_ideal {S : Type} [CommRing S] (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) (m : ℕ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (WittVector p S) where
  F γ := { carrier := {a | valuation_weight_filtration.coeff_in_filter_scaled Φ γ m a}
           zero_mem' := valuation_weight_filtration.coeff_in_filter_scaled.zero_2
           add_mem' := fun ha hb => valuation_weight_filtration.coeff_in_filter_scaled.add ha hb
           neg_mem' := fun ha => valuation_weight_filtration.coeff_in_filter_scaled.neg_mem_2 ha }
  one := valuation_weight_filtration.coeff_in_filter_scaled.multiset_nil
  mul := fun ha hb => valuation_weight_filtration.coeff_in_filter_scaled.mul ha hb

theorem filter_ideal_of_ideal_monotone {S : Type} [CommRing S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} (hΦ : Monotone Φ.F) (m : ℕ) :
    Monotone (filter_ideal_of_ideal (p := p) Φ m).F := fun _ _ h _ ha => valuation_weight_filtration.coeff_in_filter_scaled.mono hΦ ha h

end w_section

def filter_ideal_mv_poly {σ A : Type} [CommRing A] (𝔉 : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant A) (w : σ → ℕ) (k : ℤ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (MvPolynomial σ A) where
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

theorem graded_valuation_monotone {σ A : Type} [CommRing A] {𝔉 : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant A} (h_hermite_cond : Monotone 𝔉.F) (w : σ → ℕ) (k : ℤ) :
    Monotone (filter_ideal_mv_poly 𝔉 w k).F := fun _ _ h _ hP a => h_hermite_cond (by linarith) (hP a)

def weighted_degree_witt_vector_hensel_filtration {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  a.support.sup fun k => (a.coeff k).totalDegree + k

section Eval
variable {γ ι B : Type} [CommRing B]

theorem filter_eval_mvpoly_mem (𝔉 : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant B) (h_hermite_cond : Monotone 𝔉.F) {c : γ → B} {x : ι → B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    ring_hom_from_pq c x Q ∈ 𝔉.F Q.totalDegree := by
  rw [ring_hom_from_pq, coe_eval₂Hom, eval₂_eq]
  refine sum_mem fun a ha => ?_
  have frame_derivative_formula : ∀ v, Sum.elim c x v ∈ 𝔉.F 1 := fun v => by cases v <;> simp [hc, hx]
  have h1 : (∏ i ∈ a.support, Sum.elim c x i ^ a i) ∈ 𝔉.F (∑ i ∈ a.support, (a i : ℤ)) :=
    valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.finprod_2 𝔉 fun i _ => by simpa using valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.pow 𝔉 (frame_derivative_formula i) (a i)
  have h2 := 𝔉.mul (valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.map_intCast_2 𝔉 (Q.coeff a)) h1
  refine h_hermite_cond ?_ (by simpa using h2)
  have := le_totalDegree ha
  rw [Finsupp.sum] at this
  exact_mod_cast this

theorem filter_iterated_eval_mem (𝔉 : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant B) (h_hermite_cond : Monotone 𝔉.F) {c : γ → B} {x : ι → B} {Θ : B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (hΘ : Θ ∈ 𝔉.F 1) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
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
    g (ring_hom_from_pq c x Q) = ring_hom_from_pq (g ∘ c) (g ∘ x) Q := by
  show (g.comp (eval₂Hom (Int.castRingHom B) (Sum.elim c x))) Q = _
  rw [comp_eval₂Hom, RingHom.ext_int (g.comp (Int.castRingHom B)) (Int.castRingHom B')]
  have : (fun i => g (Sum.elim c x i)) = Sum.elim (g ∘ c) (g ∘ x) := funext fun i => by cases i <;> rfl
  rw [this]; rfl

theorem map_aeval_poly_commutes (g : B →+* B') (c : γ → B) (x : ι → B) (Θ : B) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    g (poly_eval_via_split_hom c x Θ a) = poly_eval_via_split_hom (g ∘ c) (g ∘ x) (g Θ) a := by
  rw [poly_eval_via_split_hom, Polynomial.hom_eval₂, poly_eval_via_split_hom]
  congr 1
  exact RingHom.ext fun Q => aeval_map_eval g c x Q

theorem iterated_eval_congruent_mod_ideal (I : Ideal B) (c : γ → B) {x x' : ι → B} {Θ tiling_type : B} (hx : ∀ i, x i - x' i ∈ I)
    (hΘ : Θ - tiling_type ∈ I) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : poly_eval_via_split_hom c x Θ a - poly_eval_via_split_hom c x' tiling_type a ∈ I := by
  have h1 : (Ideal.Quotient.mk I) ∘ x = (Ideal.Quotient.mk I) ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, map_aeval_poly_commutes, map_aeval_poly_commutes, h1, Ideal.Quotient.eq.2 hΘ]

end Eval

section Weights
variable {p : ℕ} [Fact p.Prime]

def weight_of_element (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : tree_node_tree_pullback_submodule dep) : ℕ := p ^ v.1.2

theorem weight_times_p_identity {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (J : grid_index_type fun _ : κ => n) :
    ∑ k, level_weight p J k = Finsupp.weight (weight_of_element p) J := by
  induction J using Finsupp.induction_linear with
  | zero => simp [level_weight]
  | add a b ha hb => simp only [level_weight, map_add, Finset.sum_add_distrib] at ha hb ⊢; rw [ha, hb]
  | single v k => simp [level_weight, weight_of_element, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem p_pow_relation {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (J : grid_index_type fun _ : ι => n) :
    degree_2 p 1 J * (p : ℝ) ^ n = (Finsupp.weight (weight_of_element p) J : ℝ) * p := by
  have h := weight_finsupp_identity (p := p) (dep := fun _ : ι => n) (n := n) (fun _ => le_rfl) Finset.univ J
  have h1 : indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset ι) = 1 := funext fun l => by simp [indicator_function_graded_ideal_witt_constructions]
  have h2 : indicator_nonneg_real p n (Finset.univ : Finset ι) = (weight_of_element p : tree_node_tree_pullback_submodule (fun _ : ι => n) → ℕ) :=
    funext fun v => by simp [indicator_nonneg_real, weight_of_element]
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

theorem nu_variable_sq_in_ideal (u : ν) : (X (.inl u) : MvPolynomial (ν ⊕ κ) A) ^ 2 ∈ degree_two_or_kappa_ideal ν κ A := by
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
    (hx : ∀ i, x i - x' i ∈ I) (Q : MvPolynomial (γ ⊕ ι) ℤ) : ring_hom_from_pq c x Q - ring_hom_from_pq c x' Q ∈ I := by
  have h1 : (Ideal.Quotient.mk I) ∘ x = (Ideal.Quotient.mk I) ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, aeval_map_eval, aeval_map_eval, h1]

theorem taylor_shift_in_ideal {γ : Type} (u : ν) (c : γ → MvPolynomial (ν ⊕ κ) A) {ι : Type}
    (x : ι → MvPolynomial (ν ⊕ κ) A) (Θ : MvPolynomial (ν ⊕ κ) A) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    poly_eval_via_split_hom c x (Θ + X (.inl u)) a - poly_eval_via_split_hom c x Θ a - poly_eval_via_split_hom c x Θ (Polynomial.derivative a) * X (.inl u) ∈
      degree_two_or_kappa_ideal ν κ A := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hy : (Ideal.Quotient.mk (degree_two_or_kappa_ideal ν κ A) (X (.inl u))) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact nu_variable_sq_in_ideal u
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

section section_name_39
variable {σ A : Type} [CommRing A] {𝔉 : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant A}

theorem graded_valuation_membership_iff (w : σ → ℕ) (k x : ℤ) (P : MvPolynomial σ A) :
    P ∈ (filter_ideal_mv_poly 𝔉 w k).F x ↔ ∀ a, P.coeff a ∈ 𝔉.F (x + k * Finsupp.weight w a) := Iff.rfl

theorem constant_in_filtered_subring (w : σ → ℕ) (k : ℤ) {z : A} {x : ℤ} (hz : z ∈ 𝔉.F x) :
    (C z : MvPolynomial σ A) ∈ (filter_ideal_mv_poly 𝔉 w k).F x := by
  rw [graded_valuation_membership_iff]
  intro a
  classical
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hz
  · exact zero_mem _

theorem var_in_filtration_level (h_hermite_cond : Monotone 𝔉.F) (w : σ → ℕ) {k : ℤ} (hk : 0 ≤ k) (v : σ) :
    (X v : MvPolynomial σ A) ∈ (filter_ideal_mv_poly 𝔉 w k).F 0 := by
  rw [graded_valuation_membership_iff]
  intro a
  classical
  rw [coeff_X']
  split_ifs with h
  · exact h_hermite_cond (by rw [zero_add]; exact mul_nonneg hk (Nat.cast_nonneg _)) 𝔉.one
  · exact zero_mem _

end section_name_39

section spec_map_vanishing
variable {γ Φ B : Type} {s : ℕ} (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B)

def degree_bound_witt_vector_hensel_filtration : ℕ :=
  max (1 + max (weighted_degree_witt_vector_hensel_filtration 𝓜.W) (weighted_degree_witt_vector_hensel_filtration (Polynomial.derivative 𝓜.W))) (2 + 𝓜.dl.totalDegree)

def evaluation_bound_witt_vector_hensel_filtration [Fintype Φ] : ℕ :=
  Finset.univ.sup (fun f => weighted_degree_witt_vector_hensel_filtration (𝓜.el f)) + 2 + 2 * degree_bound_witt_vector_hensel_filtration 𝓜

variable {S : Type} [CommRing S]

def witness_polynomial_witt_vector_hensel_filtration (c : γ → S) (T : Fin s → S) (Θ pointwise_eq_of_family_eq : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C pointwise_eq_of_family_eq * (poly_eval_via_split_hom (C ∘ c) (fun i => C (T i) + X (.inr i)) (C Θ + X (.inl ())) 𝓜.W -
    poly_eval_via_split_hom (C ∘ c) (C ∘ T) (C Θ) 𝓜.W - poly_eval_via_split_hom (C ∘ c) (C ∘ T) (C Θ) (Polynomial.derivative 𝓜.W) * X (.inl ()))

def derivative_witness_polynomial (c : γ → S) (T : Fin s → S) (vb : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C vb * (ring_hom_from_pq (C ∘ c) (fun i => C (T i) + X (.inr i)) 𝓜.dl - ring_hom_from_pq (C ∘ c) (C ∘ T) 𝓜.dl) * (C vb + X (.inl ()))

def valuation_subring_ring_hom_quadratic_adjoin_valuation (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S) (η η' : S) (f : Φ) : S :=
  v (𝓜.inv f) * (poly_eval_via_split_hom c (fun i => T i + ε i) (Θ + η) (𝓜.el f) * (vb + η') - poly_eval_via_split_hom c T Θ (𝓜.el f) * vb)

theorem witness_polynomial_membership (c : γ → S) (T : Fin s → S) (Θ pointwise_eq_of_family_eq : S) :
    witness_polynomial_witt_vector_hensel_filtration 𝓜 c T Θ pointwise_eq_of_family_eq ∈ degree_two_or_kappa_ideal Unit (Fin s) S := by
  have h1 := iterated_eval_congruent_mod_ideal (degree_two_or_kappa_ideal Unit (Fin s) S) (C ∘ c) (x := fun i => C (T i) + X (.inr i))
    (x' := C ∘ T) (Θ := C Θ + X (.inl ())) (tiling_type := C Θ + X (.inl ()))
    (fun i => by simpa using kappa_variable_in_ideal (ν := Unit) (A := S) i) (by simp) 𝓜.W
  have h2 := taylor_shift_in_ideal (κ := Fin s) () (C ∘ c) (C ∘ T) (C Θ) 𝓜.W
  have := Ideal.mul_mem_left _ (-C pointwise_eq_of_family_eq) (add_mem h1 h2)
  rw [witness_polynomial_witt_vector_hensel_filtration]
  convert this using 2
  ring

theorem derivative_witness_membership (c : γ → S) (T : Fin s → S) (vb : S) :
    derivative_witness_polynomial 𝓜 c T vb ∈ degree_two_or_kappa_ideal Unit (Fin s) S := by
  have h := eval_mvpoly_congruent_mod_ideal (degree_two_or_kappa_ideal Unit (Fin s) S) (C ∘ c) (x := fun i => C (T i) + X (.inr i)) (x' := C ∘ T)
    (fun i => by simpa using kappa_variable_in_ideal (ν := Unit) (A := S) i) 𝓜.dl
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h)

section diophantine_approximation_main_results
variable (𝔉 : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) (h_hermite_cond : Monotone 𝔉.F) {c : γ → S} {T : Fin s → S}
  (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1)
include h_hermite_cond hc hT

theorem witness_in_filtered_subring {Θ pointwise_eq_of_family_eq : S} (hΘ : Θ ∈ 𝔉.F 1) (h_valuation_bound_20 : pointwise_eq_of_family_eq ∈ 𝔉.F 1) :
    witness_polynomial_witt_vector_hensel_filtration 𝓜 c T Θ pointwise_eq_of_family_eq ∈ (filter_ideal_mv_poly 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0).F (degree_bound_witt_vector_hensel_filtration 𝓜) := by
  set 𝔊 := filter_ideal_mv_poly 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0
  have hm : Monotone 𝔊.F := graded_valuation_monotone h_hermite_cond _ _
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
    fun v => hm zero_le_one (var_in_filtration_level h_hermite_cond _ le_rfl v)
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 := fun h => constant_in_filtered_subring _ _ h
  have hc' : ∀ g, (C ∘ c) g ∈ 𝔊.F 1 := fun g => hC (hc g)
  have h1 := filter_iterated_eval_mem 𝔊 hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i))) (add_mem (hC hΘ) (hX (.inl ()))) 𝓜.W
  have h2 := filter_iterated_eval_mem 𝔊 hm hc' (fun i => hC (hT i)) (hC hΘ) 𝓜.W
  have h3 := 𝔊.mul (filter_iterated_eval_mem 𝔊 hm hc' (fun i => hC (hT i)) (hC hΘ) (Polynomial.derivative 𝓜.W))
    (var_in_filtration_level h_hermite_cond _ le_rfl (.inl ()))
  have h4 := sub_mem (sub_mem (hm (le_max_left (weighted_degree_witt_vector_hensel_filtration 𝓜.W : ℤ) (weighted_degree_witt_vector_hensel_filtration (Polynomial.derivative 𝓜.W))) h1)
    (hm (le_max_left (weighted_degree_witt_vector_hensel_filtration 𝓜.W : ℤ) (weighted_degree_witt_vector_hensel_filtration (Polynomial.derivative 𝓜.W))) h2))
    (hm (by simp) h3)
  have h5 := 𝔊.mul (neg_mem (hC h_valuation_bound_20)) h4
  rw [witness_polynomial_witt_vector_hensel_filtration]
  refine hm ?_ h5
  simp only [degree_bound_witt_vector_hensel_filtration]; push_cast; omega

theorem derivative_witness_in_filtered_subring {vb : S} (hvb : vb ∈ 𝔉.F 1) :
    derivative_witness_polynomial 𝓜 c T vb ∈ (filter_ideal_mv_poly 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0).F (degree_bound_witt_vector_hensel_filtration 𝓜) := by
  set 𝔊 := filter_ideal_mv_poly 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0
  have hm : Monotone 𝔊.F := graded_valuation_monotone h_hermite_cond _ _
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
    fun v => hm zero_le_one (var_in_filtration_level h_hermite_cond _ le_rfl v)
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 := fun h => constant_in_filtered_subring _ _ h
  have hc' : ∀ g, (C ∘ c) g ∈ 𝔊.F 1 := fun g => hC (hc g)
  have h1 := filter_eval_mvpoly_mem 𝔊 hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i))) 𝓜.dl
  have h2 := filter_eval_mvpoly_mem 𝔊 hm hc' (fun i => hC (hT i)) 𝓜.dl
  have h5 := 𝔊.mul (𝔊.mul (neg_mem (hC hvb)) (sub_mem h1 h2)) (add_mem (hC hvb) (hX (.inl ())))
  rw [derivative_witness_polynomial]
  refine hm ?_ h5
  simp only [degree_bound_witt_vector_hensel_filtration]; push_cast; omega

theorem evaluation_term_filtration_bound {Θ vb : S} {v : Φ → S} {ε : Fin s → S} {η η' : S} (hΘ : Θ ∈ 𝔉.F 1) (hvb : vb ∈ 𝔉.F 1)
    (frame_derivative_formula : ∀ f, v f ∈ 𝔉.F 1) (hε : ∀ i, ε i ∈ 𝔉.F 0) (hη : η ∈ 𝔉.F 0) (eta_bound : η' ∈ 𝔉.F 0) (f : Φ) :
    valuation_subring_ring_hom_quadratic_adjoin_valuation 𝓜 c T Θ vb v ε η η' f ∈ 𝔉.F (1 + (weighted_degree_witt_vector_hensel_filtration (𝓜.el f) + 1)) := by
  have h1 := filter_iterated_eval_mem 𝔉 h_hermite_cond hc (fun i => add_mem (hT i) (h_hermite_cond zero_le_one (hε i)))
    (add_mem hΘ (h_hermite_cond zero_le_one hη)) (𝓜.el f)
  have h2 := 𝔉.mul h1 (add_mem hvb (h_hermite_cond zero_le_one eta_bound))
  have h3 := 𝔉.mul (filter_iterated_eval_mem 𝔉 h_hermite_cond hc hT hΘ (𝓜.el f)) hvb
  exact 𝔉.mul (frame_derivative_formula _) (sub_mem h2 h3)

end diophantine_approximation_main_results

theorem evaluation_term_in_ideal (I : Ideal S) (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) {ε : Fin s → S} {η η' : S}
    (hε : ∀ i, ε i ∈ I) (hη : η ∈ I) (eta_bound : η' ∈ I) (f : Φ) : valuation_subring_ring_hom_quadratic_adjoin_valuation 𝓜 c T Θ vb v ε η η' f ∈ I := by
  have hX := iterated_eval_congruent_mod_ideal I c (x := fun i => T i + ε i) (x' := T) (Θ := Θ + η) (tiling_type := Θ)
    (fun i => by simpa using hε i) (by simpa using hη) (𝓜.el f)
  have : valuation_subring_ring_hom_quadratic_adjoin_valuation 𝓜 c T Θ vb v ε η η' f = v (𝓜.inv f) * ((poly_eval_via_split_hom c (fun i => T i + ε i) (Θ + η) (𝓜.el f) -
      poly_eval_via_split_hom c T Θ (𝓜.el f)) * (vb + η') + poly_eval_via_split_hom c T Θ (𝓜.el f) * η') := by rw [valuation_subring_ring_hom_quadratic_adjoin_valuation]; ring
  rw [this]
  exact I.mul_mem_left _ (add_mem (I.mul_mem_right _ hX) (I.mul_mem_left _ eta_bound))

variable {S' : Type} [CommRing S']

theorem evaluation_term_ring_hom_commutes (g : S →+* S') (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S) (η η' : S)
    (f : Φ) : g (valuation_subring_ring_hom_quadratic_adjoin_valuation 𝓜 c T Θ vb v ε η η' f) =
      valuation_subring_ring_hom_quadratic_adjoin_valuation 𝓜 (g ∘ c) (g ∘ T) (g Θ) (g vb) (g ∘ v) (g ∘ ε) (g η) (g η') f := by
  simp only [valuation_subring_ring_hom_quadratic_adjoin_valuation, map_mul, map_sub, map_add, map_aeval_poly_commutes, Function.comp_def]

theorem witness_eval2_hom_formula (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S) (Θ pointwise_eq_of_family_eq : S) :
    eval₂Hom g y (witness_polynomial_witt_vector_hensel_filtration 𝓜 c T Θ pointwise_eq_of_family_eq) = -g pointwise_eq_of_family_eq * (poly_eval_via_split_hom (g ∘ c) (fun i => g (T i) + y (.inr i))
      (g Θ + y (.inl ())) 𝓜.W - poly_eval_via_split_hom (g ∘ c) (g ∘ T) (g Θ) 𝓜.W -
      poly_eval_via_split_hom (g ∘ c) (g ∘ T) (g Θ) (Polynomial.derivative 𝓜.W) * y (.inl ())) := by
  simp only [witness_polynomial_witt_vector_hensel_filtration, map_mul, map_neg, map_sub, map_add, map_aeval_poly_commutes, Function.comp_def, eval₂Hom_C,
    eval₂Hom_X']

theorem derivative_witness_eval2_hom_formula (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S) (vb : S) :
    eval₂Hom g y (derivative_witness_polynomial 𝓜 c T vb) = -g vb * (ring_hom_from_pq (g ∘ c) (fun i => g (T i) + y (.inr i)) 𝓜.dl -
      ring_hom_from_pq (g ∘ c) (g ∘ T) 𝓜.dl) * (g vb + y (.inl ())) := by
  simp only [derivative_witness_polynomial, map_mul, map_neg, map_sub, map_add, aeval_map_eval, Function.comp_def, eval₂Hom_C,
    eval₂Hom_X']

end spec_map_vanishing

section Point
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B)

theorem equiv_truncate_iff {A : Type} [CommRing A] (m : ℕ) (a b : WittVector p A) :
    monic_kernel_generator_structure (m + 1) a b ↔ WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b := by
  rw [valuation_weight_filtration.witt_truncate_eq_iff]
  exact ⟨fun h j hj => h j (Nat.lt_succ_of_le hj), fun h j hj => h j (Nat.le_of_lt_succ hj)⟩

theorem hensel_lemma_witt_vector (lift : root_existence_lift) {A : Type} [CommRing A] [CharP A p] (m : ℕ) {c : γ → WittVector p A}
    {T ε : Fin s → WittVector p A} {Θ η η' : WittVector p A} {v : Φ → WittVector p A} (b e : Φ)
    (hP : is_cone_point 𝓜 c T Θ v) (hinv : ∀ f, v f * v (𝓜.inv f) = 1) (hb : v b * ring_hom_from_pq c T 𝓜.dl = 1)
    (he : v e * poly_eval_via_split_hom c T Θ (Polynomial.derivative 𝓜.W) = 1)
    (h_house_sum_bound : ∀ i, IsNilpotent ((ε i).coeff 0)) (h_eta_nonneg_2 : IsNilpotent (η.coeff 0))
    (hη : WittVector.truncate (m + 1) η = WittVector.truncate (m + 1) (-v e * (poly_eval_via_split_hom c (fun i => T i + ε i)
      (Θ + η) 𝓜.W - poly_eval_via_split_hom c T Θ 𝓜.W - poly_eval_via_split_hom c T Θ (Polynomial.derivative 𝓜.W) * η)))
    (eta_bound : WittVector.truncate (m + 1) η' = WittVector.truncate (m + 1)
      (-v b * (ring_hom_from_pq c (fun i => T i + ε i) 𝓜.dl - ring_hom_from_pq c T 𝓜.dl) * (v b + η'))) :
    ∃ (tiling_type : WittVector p A) (v' : Φ → WittVector p A), is_cone_point 𝓜 c (T + ε) tiling_type v' ∧
      ∀ f, monic_kernel_generator_structure (m + 1) (v' f) (v f * (1 + valuation_subring_ring_hom_quadratic_adjoin_valuation 𝓜 c T Θ (v b) v ε η η' f)) := by
  set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
  set x : Fin s → WittVector p A := fun i => T i + ε i with hx
  have cc : ∀ w : WittVector p A, WittVector.constantCoeff w = w.coeff 0 := fun _ => rfl
  have h0 : ∀ i, WittVector.constantCoeff (x i) - WittVector.constantCoeff (T i) ∈ nilradical A := fun i => by
    rw [hx, map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 (h_house_sum_bound i)
  have h_cast_nonneg_3 : WittVector.constantCoeff (Θ + η) - WittVector.constantCoeff Θ ∈ nilradical A := by
    rw [map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 h_eta_nonneg_2
  have h_is_unit_5 : IsUnit (WittVector.constantCoeff (ring_hom_from_pq c x 𝓜.dl)) := by
    have h := eval_mvpoly_congruent_mod_ideal (nilradical A) (WittVector.constantCoeff ∘ c) (x := WittVector.constantCoeff ∘ x)
      (x' := WittVector.constantCoeff ∘ T) h0 𝓜.dl
    rw [← aeval_map_eval, ← aeval_map_eval] at h
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hP.1.map WittVector.constantCoeff) (Commute.all _ _)
    rwa [add_sub_cancel] at this
  have hD : monic_kernel_generator_structure (m + 1) ((Polynomial.C (ring_hom_from_pq c x 𝓜.dl) * Polynomial.X - 1).eval (v b + η')) 0 := by
    rw [equiv_truncate_iff]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, map_sub, map_mul, map_one, map_zero, map_add]
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hb'
    simp only [map_mul, map_neg, map_sub, map_add] at eta_bound
    linear_combination (tr (ring_hom_from_pq c T 𝓜.dl)) * eta_bound +
      (1 - (tr (ring_hom_from_pq c x 𝓜.dl) - tr (ring_hom_from_pq c T 𝓜.dl)) * (tr (v b) + tr η')) * hb'
  have h_dual_deriv_3 : IsUnit (((Polynomial.derivative (Polynomial.C (ring_hom_from_pq c x 𝓜.dl) * Polynomial.X - 1)).eval
      (v b + η')).coeff 0) := by
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
      Polynomial.derivative_X, mul_one, zero_add, Polynomial.derivative_one, sub_zero, Polynomial.eval_C]
    exact h_is_unit_5
  obtain ⟨d, hd, h_log_bound_29⟩ := lift p A (m + 1) _ _ (Nat.succ_pos m) hD h_dual_deriv_3
  have moller_column_decomposition : ring_hom_from_pq c x 𝓜.dl * d = 1 := by
    simpa [sub_eq_zero] using hd
  have hW : monic_kernel_generator_structure (m + 1) ((𝓜.W.map (ring_hom_from_pq c x)).eval (Θ + η)) 0 := by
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
  have h_unique : IsUnit (((Polynomial.derivative (𝓜.W.map (ring_hom_from_pq c x))).eval (Θ + η)).coeff 0) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    change IsUnit (WittVector.constantCoeff (poly_eval_via_split_hom c x (Θ + η) (Polynomial.derivative 𝓜.W)))
    have h := iterated_eval_congruent_mod_ideal (nilradical A) (WittVector.constantCoeff ∘ c) (x := WittVector.constantCoeff ∘ x)
      (x' := WittVector.constantCoeff ∘ T) h0 h_cast_nonneg_3 (Polynomial.derivative 𝓜.W)
    rw [← map_aeval_poly_commutes, ← map_aeval_poly_commutes] at h
    have hu : IsUnit (poly_eval_via_split_hom c T Θ (Polynomial.derivative 𝓜.W)) := IsUnit.of_mul_eq_one_right (v e) he
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hu.map WittVector.constantCoeff) (Commute.all _ _)
    rwa [add_sub_cancel] at this
  obtain ⟨tiling_type, coeff_zero_eq_4, h_lift_result_2⟩ := lift p A (m + 1) _ _ (Nat.succ_pos m) hW h_unique
  rw [Polynomial.eval_map] at coeff_zero_eq_4
  refine ⟨tiling_type, fun f => d * poly_eval_via_split_hom c x tiling_type (𝓜.el f), ⟨IsUnit.of_mul_eq_one d moller_column_decomposition, coeff_zero_eq_4, fun f => ?_⟩, fun f => ?_⟩
  · change ring_hom_from_pq c x 𝓜.dl * (d * poly_eval_via_split_hom c x tiling_type (𝓜.el f)) = poly_eval_via_split_hom c x tiling_type (𝓜.el f)
    rw [← mul_assoc, moller_column_decomposition, one_mul]
  · rw [equiv_truncate_iff] at h_log_bound_29 h_lift_result_2 ⊢
    have slope_eq_lambda : tr (poly_eval_via_split_hom c x tiling_type (𝓜.el f)) = tr (poly_eval_via_split_hom c x (Θ + η) (𝓜.el f)) := by
      rw [map_aeval_poly_commutes, map_aeval_poly_commutes, h_lift_result_2]
    have hinv' := congrArg tr (hinv f)
    have hPf := congrArg tr (hP.2.2 f)
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hinv' hPf hb'
    rw [map_mul, h_log_bound_29, slope_eq_lambda]
    simp only [valuation_subring_ring_hom_quadratic_adjoin_valuation, ← hx, map_mul, map_add, map_sub, map_one]
    linear_combination (-(tr (poly_eval_via_split_hom c x (Θ + η) (𝓜.el f)) * (tr (v b) + tr η')) +
      tr (poly_eval_via_split_hom c T Θ (𝓜.el f)) * tr (v b)) * hinv' + (-tr (v b)) * hPf + tr (v f) * hb'

end Point

section Weight
variable {p : ℕ} [Fact p.Prime]

def neg_p_valuation_filtered (p : ℕ) (S : Type) [CommRing S] (κ : Type) (n : ℕ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound S fun _ : κ => n) :=
  valuation_weight_filtration.weight_filtration_valuation_weight_filtration S fun v => -(weight_of_element p v : ℤ)

theorem poly_in_neg_valuation_filter_zero {S κ : Type} [CommRing S] {n : ℕ} (P : computable_with_exp_bound S fun _ : κ => n) : P ∈ (neg_p_valuation_filtered p S κ n).F 0 := by
  have := (valuation_weight_filtration.weight_filtration_neg_iff (R := S) (w := weight_of_element p) (s := 0) (P := P)).2 fun a _ => Nat.zero_le _
  simpa [neg_p_valuation_filtered] using this

theorem poly_in_neg_valuation_filter_p_pow {S κ : Type} [CommRing S] [Fintype κ] [DecidableEq κ] {m j : ℕ}
    {P : computable_with_exp_bound S fun _ : κ => m + 1} (h : P ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => m + 1) S 1 ((p : ℝ) ^ j / p ^ m)) :
    P ∈ (neg_p_valuation_filtered p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have hw : valuation_weight_filtration.mv_polynomial_weight_lower_bound (weight_of_element p) (p ^ j) P := fun a ha => by
    have h1 : (p : ℝ) ^ j / p ^ m ≤ degree_2 p 1 a := ((mem_restrictSupport_iff _).1 h) (Finset.mem_coe.2 ha)
    have h2 := p_pow_relation (p := p) a
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have key : (p : ℝ) ^ j / p ^ m * p ^ (m + 1) = p ^ j * p := by field_simp; ring
    have h3 : (p : ℝ) ^ j * p ≤ (Finsupp.weight (weight_of_element p) a : ℝ) * p := by
      rw [← key, ← h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    exact_mod_cast le_of_mul_le_mul_right h3 hp
  have := (valuation_weight_filtration.weight_filtration_neg_iff (R := S) (w := weight_of_element p) (s := p ^ j)).2 hw
  simpa [neg_p_valuation_filtered] using this

theorem coeff_in_neg_valuation_filter {S κ : Type} [CommRing S] {m j : ℕ} (i : κ) (hj : j ≤ m) :
    (teichm_ller_lift p (fun _ : κ => m + 1) S i).coeff j ∈ (neg_p_valuation_filtered p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have h : (teichm_ller_lift p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [teichm_ller_lift, hj]
  rw [h]
  have := valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := S) (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => -(weight_of_element p v : ℤ)) ⟨(i, j), Nat.lt_succ_of_le hj⟩
  simpa [weight_of_element, neg_p_valuation_filtered] using this

theorem map_witt_truncate_eq_truncate_eps {S A κ : Type} [CommRing S] [CommRing A] {m : ℕ} (g : S →+* A)
    (ε : κ → WittVector p A) (i : κ) :
    WittVector.truncate (m + 1) (WittVector.map (eval₂Hom g fun x : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (ε x.1.1).coeff x.1.2)
      (teichm_ller_lift p (fun _ : κ => m + 1) S i)) = WittVector.truncate (m + 1) (ε i) := by
  refine valuation_weight_filtration.witt_truncate_eq_iff.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  have h : (teichm_ller_lift p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by simp [teichm_ller_lift, hj]
  rw [h]
  exact eval₂Hom_X' _ _ _

theorem coeff_is_nilpotent_under_ev_bound {A κ K : Type} [CommRing A] [Field K] [Algebra K A] [Fintype κ] [DecidableEq κ]
    {m t : ℕ} (ε : tree_truncation_data p κ A) (hε : ∀ J : grid_index_type fun _ : κ => m + 1, (t : ℝ) ≤ degree_2 p 1 J → ev K _ ε (monomial J 1) = 0)
    (x : tree_node_tree_pullback_submodule (fun _ : κ => m + 1)) : IsNilpotent ((ε x.1.1).coeff x.1.2) := by
  refine ⟨t * p ^ (m + 1), ?_⟩
  have total_coeff_degree : (t : ℝ) ≤ degree_2 p 1 (Finsupp.single x (t * p ^ (m + 1))) := by
    have h2 := p_pow_relation (p := p) (Finsupp.single x (t * p ^ (m + 1)))
    have hw : Finsupp.weight (weight_of_element p) (Finsupp.single x (t * p ^ (m + 1))) = t * p ^ (m + 1) * p ^ x.1.2 := by
      rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [weight_of_element, smul_eq_mul]
    rw [hw] at h2
    push_cast at h2
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have hpn : (0 : ℝ) < (p : ℝ) ^ (m + 1) := by positivity
    have pairing_eval : degree_2 p 1 (Finsupp.single x (t * p ^ (m + 1))) = t * ((p : ℝ) ^ x.1.2 * p) := by
      apply mul_right_cancel₀ hpn.ne'
      rw [h2]; ring
    rw [pairing_eval]
    exact le_mul_of_one_le_right (Nat.cast_nonneg t) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1) hp1)
  have h0 := hε _ total_coeff_degree
  simp only [ev, aeval_monomial, map_one, one_mul] at h0
  rwa [Finsupp.prod_single_index (by simp)] at h0

end Weight

end bounded_height_framework.V.graded_valuation_witt_vectors.witt_vector_hensel_filtration
