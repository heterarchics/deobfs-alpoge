module
public import Mathlib

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {R S : Type} [CommRing R] [CommRing S]

def coeff_one_and_degree_le (n : ℕ) (q : R[X]) : Prop := q.coeff n = 1 ∧ q.natDegree ≤ n

def product_coeff_one (n : ℕ) (l q : R[X]) : Prop := (l * q).coeff n = 1

def jointly_injective_family {Ω : Type*} {S : Ω → Type} [∀ o, CommRing (S o)] (f : ∀ o, R →+* S o) : Prop :=
  ∀ r, (∀ o, f o r = 0) → r = 0

def coeff_range (q : R[X]) : Set R := Set.range q.coeff

def bivariate_coeff_range (q : R[X][Y]) : Set R := Set.range fun nat_log_eval : ℕ × ℕ => (q.coeff nat_log_eval.2).coeff nat_log_eval.1

theorem coeff_one_and_degree_le.G_c_monic_and_degree_properties {n : ℕ} {q : R[X]} (h : coeff_one_and_degree_le n q) : q.Monic := by
  exact monic_of_natDegree_le_of_coeff_eq_one n h.2 h.1

theorem coeff_one_and_degree_le.nat_degree_equals_A_degree [Nontrivial R] {n : ℕ} {q : R[X]} (h : coeff_one_and_degree_le n q) : q.natDegree = n := by
  exact natDegree_eq_of_le_of_coeff_ne_zero h.2 (by rw [h.1]; exact one_ne_zero)

theorem monic_degree_eq_implies_coeff_one {n : ℕ} {q : R[X]} (h : q.Monic) (hn : q.natDegree = n) : coeff_one_and_degree_le n q := by
  subst hn
  exact ⟨h.coeff_natDegree, le_rfl⟩

theorem coeff_one_and_degree_le.map {n : ℕ} {q : R[X]} (h : coeff_one_and_degree_le n q) (f : R →+* S) : coeff_one_and_degree_le n (q.map f) := by
  exact ⟨by rw [coeff_map, h.1, map_one], natDegree_map_le.trans h.2⟩

theorem product_coeff_one.map {n : ℕ} {l q : R[X]} (h : product_coeff_one n l q) (f : R →+* S) :
    product_coeff_one n (l.map f) (q.map f) := by
  unfold product_coeff_one at h ⊢
  rw [← Polynomial.map_mul, coeff_map, h, map_one]

theorem product_coeff_one.ne_zero_of_equiv [Nontrivial R] {n : ℕ} {l q : R[X]} (h : product_coeff_one n l q) : q ≠ 0 := by
  rintro rfl
  unfold product_coeff_one at h
  rw [mul_zero, coeff_zero] at h
  exact zero_ne_one h

theorem finite_zero_set_univariate (q : R[X]) : (coeff_range q).Finite := by
  refine (((Set.finite_Iic q.natDegree).image q.coeff).insert 0).subset ?_
  rintro _ ⟨i, rfl⟩
  by_cases hi : i ≤ q.natDegree
  · exact Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩
  · exact Set.mem_insert_iff.2 (Or.inl (coeff_eq_zero_of_natDegree_lt (not_le.1 hi)))

theorem finite_zero_set_bivariate (q : R[X][Y]) : (bivariate_coeff_range q).Finite := by
  refine ((Set.finite_Iic q.natDegree).biUnion fun j _ => finite_zero_set_univariate (q.coeff j)).subset ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  by_cases hj : j ≤ q.natDegree
  · exact Set.mem_biUnion (x := j) hj ⟨i, rfl⟩
  · refine Set.mem_biUnion (x := 0) (Nat.zero_le _) ⟨(q.coeff 0).natDegree + 1, ?_⟩
    simp only
    rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hj), coeff_zero,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]

theorem zero_set_map_univariate (q : R[X]) (f : R →+* S) : coeff_range (q.map f) = f '' coeff_range q := by
  ext x
  simp [coeff_range, coeff_map]

theorem zero_set_map_bivariate (q : R[X][Y]) (f : R →+* S) : bivariate_coeff_range (q.map (mapRingHom f)) = f '' bivariate_coeff_range q := by
  ext x
  simp [bivariate_coeff_range, coeff_map]

theorem lattice_lift_subring {A : Subring R} {q : R[X]} (h : coeff_range q ⊆ A) :
    ∃ q' : A[X], q'.map A.subtype = q := by
  have hl : q ∈ lifts A.subtype :=
    (lifts_iff_coeff_lifts q).2 fun n => ⟨⟨q.coeff n, h ⟨n, rfl⟩⟩, rfl⟩
  exact (lifts_iff_set_range q).1 hl

theorem coefficients_in_subring_lift_bivariate {A : Subring R} {q : R[X][Y]} (h : bivariate_coeff_range q ⊆ A) :
    ∃ q' : A[X][Y], q'.map (mapRingHom A.subtype) = q := by
  have hl : q ∈ lifts (mapRingHom A.subtype) := by
    refine (lifts_iff_coeff_lifts q).2 fun j => ?_
    obtain ⟨p, hp⟩ := lattice_lift_subring (A := A) (q := q.coeff j) (by
      rintro _ ⟨i, rfl⟩
      exact h ⟨(i, j), rfl⟩)
    exact ⟨p, hp⟩
  exact (lifts_iff_set_range q).1 hl

theorem closure_finite_type {s : Set R} (hs : s.Finite) : Algebra.FiniteType ℤ (Subring.closure s) := by
  have hfg : (Algebra.adjoin ℤ s).FG := Subalgebra.fg_def.2 ⟨s, hs, rfl⟩
  exact ((Subalgebra.fg_iff_finiteType _).1 hfg).equiv (Subring.closureEquivAdjoinInt s).symm

namespace jointly_injective_family

variable {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o} (hf : jointly_injective_family f)
include hf

theorem eq {a b : R} (h : ∀ o, f o a = f o b) : a = b := by
  exact sub_eq_zero.1 (hf _ fun o => by rw [map_sub, h o, sub_self])

theorem polynomial : jointly_injective_family fun o => mapRingHom (f o) := by
  intro p hp
  ext n
  rw [coeff_zero]
  refine hf _ fun o => ?_
  have := congrArg (fun r : (T o)[X] => r.coeff n) (hp o)
  simpa [coeff_map] using this

theorem polynomial_ring_homomorphism_subring (A : Subring R) : jointly_injective_family fun o => (f o).comp A.subtype := by
  intro a ha
  exact Subtype.ext (hf _ ha)

theorem natDegree_bounded_by_family {n : ℕ} {q : R[X]} (h : ∀ o, (q.map (f o)).natDegree ≤ n) : q.natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  refine hf _ fun o => ?_
  rw [← coeff_map]
  exact natDegree_le_iff_coeff_eq_zero.1 (h o) N hN

theorem degree_le_bounded_by_family {n : ℕ} {q : R[X]} (h : ∀ o, coeff_one_and_degree_le n (q.map (f o))) : coeff_one_and_degree_le n q := by
  refine ⟨hf.eq fun o => ?_, hf.natDegree_bounded_by_family fun o => (h o).2⟩
  rw [map_one, ← coeff_map]
  exact (h o).1

theorem divisibility_by_family {n : ℕ} {l q : R[X]} (h : ∀ o, product_coeff_one n (l.map (f o)) (q.map (f o))) :
    product_coeff_one n l q := by
  unfold product_coeff_one at h ⊢
  refine hf.eq fun o => ?_
  rw [map_one, ← coeff_map, Polynomial.map_mul]
  exact h o

theorem monic_divisibility_by_family {G E : R[X]} (hG : G.Monic) (h : ∀ o, G.map (f o) ∣ E.map (f o)) : G ∣ E := by
  rw [← modByMonic_eq_zero_iff_dvd hG]
  refine hf.polynomial _ fun o => ?_
  rw [coe_mapRingHom, map_modByMonic _ hG]
  exact (modByMonic_eq_zero_iff_dvd (hG.map _)).2 (h o)

end jointly_injective_family

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
