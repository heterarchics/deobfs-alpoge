module
public import Proofs.bivariate_poly_coefficients

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

abbrev family_of_predicates (ι : Type) : Type 1 := ∀ (R : Type) [CommRing R], (ι → R) → Prop

abbrev family_of_polynomials (ι : Type) : Type 1 := ∀ (R : Type) [CommRing R], (ι → R) → R[X][Y]

variable {ι ι' : Type}

def ring_like_structure_on_relation (P : family_of_predicates ι) : Prop :=
  ∃ I : Ideal (MvPolynomial ι ℤ), ∀ (R : Type) [CommRing R] (x : ι → R),
    P R x ↔ ∀ q ∈ I, MvPolynomial.aeval x q = 0

def commutes_with_ring_map_linear_recurrence_and_polynomial_bounds (E : family_of_polynomials ι) : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (x : ι → R),
    E S (fun l => f (x l)) = (E R x).map (mapRingHom f)

private theorem valuation_ring_hom_aeval_compat {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : ι → R)
    (q : MvPolynomial ι ℤ) : f (MvPolynomial.aeval x q) = MvPolynomial.aeval (fun l => f (x l)) q := by
  have := congrArg (fun g : MvPolynomial ι ℤ →ₐ[ℤ] S => g q) (MvPolynomial.comp_aeval x f.toIntAlgHom)
  simpa using this

private theorem set_defines_ideal_predicate {P : family_of_predicates ι} (T : Set (MvPolynomial ι ℤ))
    (hT : ∀ (R : Type) [CommRing R] (x : ι → R), P R x ↔ ∀ q ∈ T, MvPolynomial.aeval x q = 0) : ring_like_structure_on_relation P := by
  refine ⟨Ideal.span T, fun R _ x => (hT R x).trans ⟨fun h q hq => ?_, fun h q hq => h q (Ideal.subset_span hq)⟩⟩
  have hle : Ideal.span T ≤ RingHom.ker (MvPolynomial.aeval x) :=
    Ideal.span_le.mpr fun q hq => RingHom.mem_ker.mpr (h q hq)
  exact RingHom.mem_ker.mp (hle hq)

namespace commutes_with_ring_map_linear_recurrence_and_polynomial_bounds

variable {E E' : family_of_polynomials ι}

theorem block_to_move (l : ι) : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun _ _ x => C (C (x l)) := by
  intro R S _ _ f x
  simp

theorem natCast (n : ℕ) : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds (ι := ι) fun R _ _ => (n : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem one_2 : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds (ι := ι) fun R _ _ => (1 : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem indeterminate_X_commutes_with_ring_map : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds (ι := ι) fun R _ _ => (C X : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem var_Y : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds (ι := ι) fun R _ _ => (Y : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem add (h : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E) (h' : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E') : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun R _ x => E R x + E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_add]

theorem sub_2 (h : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E) (h' : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E') : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun R _ x => E R x - E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_sub]

theorem mul (h : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E) (h' : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E') : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun R _ x => E R x * E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_mul]

theorem pow (h : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E) (n : ℕ) : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun R _ x => E R x ^ n := by
  intro R S _ _ f x
  simp only [h R S f x, Polynomial.map_pow]

theorem finsum_x {α : Type} (s : Finset α) {E : α → family_of_polynomials ι} (h : ∀ a ∈ s, commutes_with_ring_map_linear_recurrence_and_polynomial_bounds (E a)) :
    commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun R _ x => ∑ a ∈ s, E a R x := by
  intro R S _ _ f x
  rw [Polynomial.map_sum]
  exact Finset.sum_congr rfl fun a ha => h a ha R S f x

theorem finset_prod_x {α : Type} (s : Finset α) {E : α → family_of_polynomials ι} (h : ∀ a ∈ s, commutes_with_ring_map_linear_recurrence_and_polynomial_bounds (E a)) :
    commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun R _ x => ∏ a ∈ s, E a R x := by
  intro R S _ _ f x
  rw [Polynomial.map_prod]
  exact Finset.prod_congr rfl fun a ha => h a ha R S f x

theorem bounded_poly_derivative (h : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E) : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun R _ x => Polynomial.derivative (E R x) := by
  intro R S _ _ f x
  simp only [h R S f x, Polynomial.derivative_map]

theorem unary_op (h : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E) : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun R _ x => bounded_height_framework.linear_recurrence_and_polynomial_bounds.unary_op (E R x) := by
  intro R S _ _ f x
  simp only [h R S f x, partial_derivative_map_commute]

theorem binary_op (h : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E) (h' : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E') : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun R _ x => bounded_height_framework.linear_recurrence_and_polynomial_bounds.binary_op (E R x) (E' R x) := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, map_commute_linear_recurrence_and_polynomial_bounds_2]

theorem ternary_op {E'' : family_of_polynomials ι} (h : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E) (h' : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E') (h'' : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E'') :
    commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun R _ x => bounded_height_framework.linear_recurrence_and_polynomial_bounds.ternary_op (E R x) (E' R x) (E'' R x) := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, h'' R S f x, map_commute_linear_recurrence_and_polynomial_bounds_3]

theorem modby_mono (h : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E) (h' : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E') (hm : ∀ (R : Type) [CommRing R] (x : ι → R), (E' R x).Monic) :
    commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun R _ x => E R x %ₘ E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_modByMonic _ (hm R x)]

theorem divby_mono (h : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E) (h' : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E') (hm : ∀ (R : Type) [CommRing R] (x : ι → R), (E' R x).Monic) :
    commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun R _ x => E R x /ₘ E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_divByMonic _ (hm R x)]

private theorem bivariate_swap_map_commute {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : R[X][Y]) :
    Bivariate.swap (p.map (mapRingHom f)) = (Bivariate.swap p).map (mapRingHom f) := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' => simp only [Polynomial.map_add, map_add, hp, hp']
  | monomial n q =>
    induction q using Polynomial.induction_on' with
    | add q q' hq hq' => simp only [Polynomial.map_add, map_add, hq, hq']
    | monomial m r => simp [Polynomial.map_monomial, Bivariate.swap_monomial_monomial]

theorem swap (h : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E) : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun R _ x => Bivariate.swap (E R x) := by
  intro R S _ _ f x
  simp only [h R S f x, bivariate_swap_map_commute]

theorem coeff_as_constant (h : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E) (j : ℕ) : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun R _ x => C ((E R x).coeff j) := by
  intro R S _ _ f x
  simp [h R S f x, Polynomial.coeff_map]

theorem coeff (h : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E) (i j : ℕ) : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun R _ x => C (C (((E R x).coeff j).coeff i)) := by
  intro R S _ _ f x
  simp [h R S f x, Polynomial.coeff_map]

theorem sum_monomial_from_coefficients {d : ℕ} (l : bounded_degree_index d → ι) : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun _ _ x => bounded_height_framework.linear_recurrence_and_polynomial_bounds.sum_monomial_from_coefficients fun q => x (l q) := by
  intro R S _ _ f x
  exact coeff_map_ring_hom_linear_recurrence_and_polynomial_bounds f _

theorem variable_renaming_is_polynomial {d : ℕ} (l : bounded_degree_index d → ι) :
    commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun _ _ x => bounded_height_framework.linear_recurrence_and_polynomial_bounds.variable_renaming_is_polynomial fun q => x (l q) := by
  intro R S _ _ f x
  exact monic_polynomial_map_ring_hom f _

theorem specific_monomial_is_polynomial (n : ℕ) (a : Fin (n + 1) × Fin (n - 1)) :
    commutes_with_ring_map_linear_recurrence_and_polynomial_bounds (ι := ι) fun R _ _ => bounded_height_framework.linear_recurrence_and_polynomial_bounds.specific_monomial_is_polynomial R n a := by
  intro R S _ _ f x
  simp [bounded_height_framework.linear_recurrence_and_polynomial_bounds.specific_monomial_is_polynomial, Polynomial.map_monomial]

theorem comp (h : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E) (j : ι → ι') : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun R _ x => E R fun l => x (j l) := by
  intro R S _ _ f x
  exact h R S f fun l => x (j l)

private theorem polynomial_eval_via_integer_map (h : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E) (R : Type) [CommRing R] (x : ι → R) :
    E R x = (E (MvPolynomial ι ℤ) MvPolynomial.X).map (mapRingHom (MvPolynomial.aeval x).toRingHom) := by
  have hx : (fun l => (MvPolynomial.aeval x).toRingHom (MvPolynomial.X l : MvPolynomial ι ℤ)) = x := funext fun l => by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
  have := h (MvPolynomial ι ℤ) R (MvPolynomial.aeval x).toRingHom MvPolynomial.X
  rwa [hx] at this

end commutes_with_ring_map_linear_recurrence_and_polynomial_bounds

namespace ring_like_structure_on_relation

variable {P Q : family_of_predicates ι} {E E' : family_of_polynomials ι}

theorem congr (h : ring_like_structure_on_relation P) (hPQ : ∀ (R : Type) [CommRing R] (x : ι → R), P R x ↔ Q R x) : ring_like_structure_on_relation Q := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun R _ x => (hPQ R x).symm.trans (hI R x)⟩

theorem maps_to_zero (h : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E) : ring_like_structure_on_relation fun R _ x => E R x = 0 := by
  refine set_defines_ideal_predicate (Set.range fun p : ℕ × ℕ => ((E (MvPolynomial ι ℤ) MvPolynomial.X).coeff p.2).coeff p.1)
    fun R _ x => ?_
  rw [h.polynomial_eval_via_integer_map R x, Set.forall_mem_range]
  constructor
  · intro hE p
    have := congrArg (fun u : R[X][Y] => (u.coeff p.2).coeff p.1) hE
    simpa [Polynomial.coeff_map] using this
  · intro hE
    ext j i
    simpa [Polynomial.coeff_map] using hE (i, j)

theorem eq (h : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E) (h' : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E') : ring_like_structure_on_relation fun R _ x => E R x = E' R x :=
  (maps_to_zero (h.sub_2 h')).congr fun _ _ _ => sub_eq_zero

theorem aeval_in_filtered_ring_exact_weight (q q' : MvPolynomial ι ℤ) :
    ring_like_structure_on_relation fun _ _ x => MvPolynomial.aeval x q = MvPolynomial.aeval x q' :=
  set_defines_ideal_predicate {q - q'} fun _ _ x => by simp [sub_eq_zero]

theorem monic_divisibility_by_family (h : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E) (h' : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E') (hm : ∀ (R : Type) [CommRing R] (x : ι → R), (E R x).Monic) :
    ring_like_structure_on_relation fun R _ x => E R x ∣ E' R x :=
  (maps_to_zero (h'.modby_mono h hm)).congr fun R _ x => Polynomial.modByMonic_eq_zero_iff_dvd (hm R x)

theorem ramsey_and (h : ring_like_structure_on_relation P) (h' : ring_like_structure_on_relation Q) : ring_like_structure_on_relation fun R _ x => P R x ∧ Q R x := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := h'
  refine set_defines_ideal_predicate ((I : Set (MvPolynomial ι ℤ)) ∪ J) fun R _ x => ?_
  rw [hI R x, left_kernel_of_one_minus_eps R x]
  simp only [Set.mem_union, SetLike.mem_coe]
  exact ⟨fun hx q hq => hq.elim (hx.1 q) (hx.2 q), fun hx => ⟨fun q hq => hx q (.inl hq), fun q hq => hx q (.inr hq)⟩⟩

theorem forall' {α : Sort*} {P : α → family_of_predicates ι} (h : ∀ a, ring_like_structure_on_relation (P a)) : ring_like_structure_on_relation fun R _ x => ∀ a, P a R x := by
  choose I hI using h
  refine set_defines_ideal_predicate (⋃ a, (I a : Set (MvPolynomial ι ℤ))) fun R _ x => ?_
  simp only [hI _ R x, Set.mem_iUnion, SetLike.mem_coe]
  exact ⟨fun hx q ⟨a, hq⟩ => hx a q hq, fun hx a q hq => hx q ⟨a, hq⟩⟩

theorem comp (h : ring_like_structure_on_relation P) (j : ι → ι') : ring_like_structure_on_relation fun R _ x => P R fun l => x (j l) := by
  obtain ⟨I, hI⟩ := h
  refine set_defines_ideal_predicate (MvPolynomial.rename j '' (I : Set (MvPolynomial ι ℤ))) fun R _ x => ?_
  rw [hI R, Set.forall_mem_image]
  simp only [MvPolynomial.aeval_rename, SetLike.mem_coe]
  rfl

theorem map (h : ring_like_structure_on_relation P) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {x : ι → R} (hx : P R x) :
    P S fun l => f (x l) := by
  obtain ⟨I, hI⟩ := h
  refine (hI S _).mpr fun q hq => ?_
  rw [← valuation_ring_hom_aeval_compat, (hI R x).mp hx q hq, map_zero]

theorem t_condition_local_global (h : ring_like_structure_on_relation P) {R Ω : Type} [CommRing R] {S : Ω → Type} [∀ o, CommRing (S o)]
    (f : ∀ o, R →+* S o) (hf : ∀ r, (∀ o, f o r = 0) → r = 0) {x : ι → R} (hx : ∀ o, P (S o) fun l => f o (x l)) :
    P R x := by
  obtain ⟨I, hI⟩ := h
  refine (hI R x).mpr fun q hq => hf _ fun o => ?_
  rw [valuation_ring_hom_aeval_compat]
  exact (hI (S o) _).mp (hx o) q hq

theorem approximation_parametrized_family {α : Type} [DecidableEq α] {d : ℕ} (l : α → bounded_degree_index d → ι) {v : α → family_of_polynomials ι}
    (h : ∀ a, commutes_with_ring_map_linear_recurrence_and_polynomial_bounds (v a)) : ring_like_structure_on_relation fun R _ x => dual_basis_condition_linear_recurrence_and_polynomial_bounds (fun a q => x (l a q)) fun a => v a R x := by
  refine forall' fun a => forall' fun b => ?_
  have hE : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun R _ x =>
      ∑ q : bounded_degree_index d, C (C (x (l a q))) * C (C (((v b R x).coeff q.1.2.val).coeff q.1.1.val)) :=
    commutes_with_ring_map_linear_recurrence_and_polynomial_bounds.finsum_x _ fun q _ => (commutes_with_ring_map_linear_recurrence_and_polynomial_bounds.block_to_move _).mul ((h b).coeff _ _)
  refine (eq hE (commutes_with_ring_map_linear_recurrence_and_polynomial_bounds.natCast (if a = b then 1 else 0))).congr fun R _ x => ?_
  have hc : (((if a = b then 1 else 0 : ℕ)) : R[X][Y]) = C (C (if a = b then 1 else 0)) := by
    split_ifs <;> simp
  simp only [← map_mul, ← map_sum, hc, C_inj]
  rfl

end ring_like_structure_on_relation

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
