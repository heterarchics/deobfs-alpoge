import Proofs.transcendence_rank
import Proofs.bounded_equivalence_classes

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.M.factorization_of_derivative
open MvPolynomial Set Function fast_growing_bounds_algebraic.K
open scoped Classical
variable {k κ : Type} [Field k] [Algebra k ℂ] [Fintype κ] {C : (κ → ℂ) → (κ → ℂ) → Prop} {R d i : ℕ}

theorem theta_proportionality (S : Set (κ → ℂ)) (d : ℕ) : ∃ a : (κ → Fin (d + 1)) → (κ → Fin (d + 1)) → ℂ, ∀ w,
    w ∈ equivariant_differentiability k C S d ↔ C w w ∧ ∀ l, ∑ μ, a l μ * ∏ i, w i ^ (μ i : ℕ) = 0 := by
  let ν := fun (w : κ → ℂ) (μ : κ → Fin (d + 1)) => ∏ i, w i ^ (μ i : ℕ)
  obtain ⟨U, c⟩ := (Submodule.span ℂ (ν '' equivariant_differentiability k C S d)).exists_isCompl
  have e : ∀ v, (∀ l, ∑ μ, LinearMap.toMatrix' (U.projection _ c.symm) l μ * v μ = 0) ↔ v ∈ Submodule.span ℂ (ν '' equivariant_differentiability k C S d) := fun v => by
    rw [← Submodule.projection_apply_eq_zero_iff c.symm, ← LinearMap.toMatrix'_mulVec]
    exact funext_iff.symm
  refine ⟨_, fun w => ⟨fun h => ⟨h.1, (e _).2 (Submodule.subset_span ⟨w, h, rfl⟩)⟩, fun h => ⟨h.1, fun P l z => ?_⟩⟩⟩
  let f : ((κ → Fin (d + 1)) → ℂ) →ₗ[ℂ] ℂ := ∑ μ ∈ P.support, algebraMap k ℂ (P.coeff μ) • LinearMap.proj fun i => Fin.ofNat (d + 1) (μ i)
  have q : ∀ u, f (ν u) = aeval u P := fun u => by
    rw [aeval_def, eval₂_eq', LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun μ m => congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => congrArg (u i ^ ·) (Nat.mod_eq_of_lt
      (Nat.lt_succ_of_le ((monomial_le_degreeOf i m).trans ((degreeOf_le_totalDegree P i).trans l)))))
  exact (q w).symm.trans ((Submodule.span_le (p := LinearMap.ker f)).2 (by rintro _ ⟨u, t, rfl⟩; exact (q u).trans (t.2 P l z)) ((e _).1 h.2))
theorem shift_add_growth_bound_predicates (i j R : ℕ) : A i (A j R) = A (i + j) R := (iterate_add_apply _ i j R).symm
theorem bound_A_jR_ge_R (j R : ℕ) : R ≤ A j R := id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) j R
variable (witt_ideal : lie_ideal_nerette_bound) (alternating_form : bounded_equivalence_instance_one) (r : weight_pair_condition k C)
include witt_ideal alternating_form r
theorem minimal_primes_degree_bound (b : growth_param_conditions R) (c : Fintype.card κ ≤ R) (g : complex_invariance R fun p : (κ → ℂ) × (κ → ℂ) => C p.1 p.2) (hd : d ≤ R) (hi : i ≤ R) (S : Set (κ → ℂ)) :
    (vanishingIdeal ℂ ((structure_morphism_data C)^[i] (equivariant_differentiability k C S d))).minimalPrimes.ncard ≤ A 34 R ∧
      ∀ q ∈ (vanishingIdeal ℂ ((structure_morphism_data C)^[i] (equivariant_differentiability k C S d))).minimalPrimes, q = Ideal.span {f ∈ q | f.totalDegree ≤ A 34 R} := by
  obtain ⟨a, e⟩ := theta_proportionality (k := k) (C := C) S d
  have := alternating_form.sc_from_ack_two b
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card κ) 0 := ⟨c⟩
  have : sc_reaches_class (sc_from_ack_two b) d 0 := ⟨hd⟩
  have : sc_reaches_class (sc_from_ack_two b) i 0 := ⟨hi⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two b) g).comp₂ (S := fun _ => C)
  have h := witt_ideal ((κ → Fin (d + 1)) → (κ → Fin (d + 1)) → ℂ) κ _ (fun p => C p.2 p.2 ∧ ∀ t : Fin (i + 1) → κ → ℂ, t 0 = p.2 →
    (∀ j : Fin i, C (t j.castSucc) (t j.succ)) → C (t (Fin.last i)) (t (Fin.last i)) ∧
      ∀ l, ∑ μ, p.1 l μ * ∏ x, t (Fin.last i) x ^ (μ x : ℕ) = 0) a ((sc_from_ack_two b).f_preserves_bound 30) (count_in_set _ _ _) (count_in_set _ _ _) (bounded_equivalence_monotone (sc_from_ack_two b) 30)
  rw [← shift_add_growth_bound_predicates 4 30, Set.ext fun w => (iterate_mem_iff_path closure_set_satisfies_condition.1 r i w).trans (show _ ↔ w ∈ {w | _} from and_congr_right' (forall₃_congr fun t _ _ => e _))]
  exact ⟨h.1, fun q u => (h.2 q (mem_insert_of_mem _ u)).1⟩
variable [Countable k] {B : ℕ → Set (κ → ℂ)} {O : Set (κ → ℂ)}
  (s : ∀ ρ, ∀ w ∈ B ρ, C w w ∧ (∃ b' : κ → k, w = algebraMap k ℂ ∘ b') ∧ ∀ y, C w y → y ∈ B (ρ + 1))
  (cn : ∀ Y : Set (κ → ℂ), (∀ y ∈ Y, ∀ y', C y y' → y' ∈ Y) → ∀ ρ, ∀ b ∈ B ρ, b ∈ Y → O ⊆ Y) (n : (B 0).Nonempty)
include s cn n
theorem subset_of_truncated_vanishing_set (m : ℕ) : ∀ R ρ, growth_param_conditions R → Fintype.card κ ≤ R → (complex_invariance R fun p : (κ → ℂ) × (κ → ℂ) => C p.1 p.2) → m * (A 70)^[m] R ≤ ρ →
    (∀ w ∈ equivariant_differentiability k C (B ρ) R, rank_in_subset k w < m) → O ⊆ equivariant_differentiability k C (B ρ) R := by
  have monomial_to_poly : Monotone B := monotone_nat_of_le_succ fun ρ w h => (s ρ w h).2.2 w (s ρ w h).1
  have block_extract_lower_right : ∀ {ρ ρ' d}, ρ ≤ ρ' → B ρ ⊆ equivariant_differentiability k C (B ρ') d := fun l w h => ⟨(s _ w h).1, fun _ _ z => z w (monomial_to_poly l h)⟩
  have ball : ∀ V i ρ, B (ρ + i) ⊆ V → B ρ ⊆ (structure_morphism_data C)^[i] V := fun V i => i.rec (fun _ => id) fun i h ρ u w t => by
    rw [iterate_succ_apply']
    exact ⟨(s ρ w t).1, fun y a => h (ρ + 1) (by rwa [add_right_comm]) ((s ρ w t).2.2 y a)⟩
  induction m with
  | zero => exact fun R ρ _ _ _ _ h => (not_lt_bot (h _ (block_extract_lower_right ρ.zero_le n.choose_spec))).elim
  | succ m ih =>
    intro R ρ b c g l h
    have l1 : A 70 R ≤ (A 70)^[m] (A 70 R) := id_le_iterate_of_id_le (bound_A_jR_ge_R 70) m _
    rw [iterate_succ_apply, add_one_mul] at l
    obtain ⟨ρ, rfl⟩ := Nat.exists_eq_add_of_le' (l1.trans ((Nat.le_add_left _ _).trans l))
    replace h : ∀ w ∈ equivariant_differentiability k C (B (ρ + A 70 R)) R, rank_in_subset k w ≤ m := fun w u => Order.le_of_lt_add_one (h w u)
    obtain ⟨i, li, st⟩ := stop r closure_set_satisfies_condition h (minimal_primes_degree_bound witt_ideal alternating_form r (i := 0) b c g le_rfl R.zero_le _).1
    have t := minimal_primes_degree_bound witt_ideal alternating_form r (b.trans (bound_A_jR_ge_R 34 R)) (c.trans (bound_A_jR_ge_R 34 R)) (P.approx_relation_monotone_approximation_and_algebraic_transfer g (bound_A_jR_ge_R 34 R)) (bound_A_jR_ge_R 34 R) li (B (ρ + A 70 R))
    rw [iterate_succ_apply'] at st
    rw [shift_add_growth_bound_predicates] at t
    obtain ⟨Y, one_le_y_x, y2, x, x1, c0_prime_bound⟩ | o := drop r (iterate_preserves_property_transcendence_vanishing_closure r closure_set_satisfies_condition i) (fun w u => h w (iterate_subset_base i u)) st
      (ball _ i ρ (block_extract_lower_right (Nat.add_le_add_left (li.trans ((sc_from_ack_two b).up (i := 34) (j := 70))) ρ))) (fun x u => (s ρ x u).2.1) t.1 t.2
      (count_in_set (sc_from_ack_two b) ((sc_from_ack_two b).tower_10_pow_100 68 * (sc_from_ack_two b).tower_10_pow_100 68) 70)
    · exact (cn Y y2 ρ x x1 c0_prime_bound).trans (one_le_y_x.trans (iterate_subset_base i))
    exact fun w u => (ih (A 70 R) ρ (b.trans (bound_A_jR_ge_R 70 R)) (c.trans (bound_A_jR_ge_R 70 R)) (P.approx_relation_monotone_approximation_and_algebraic_transfer g (bound_A_jR_ge_R 70 R)) (by omega) o u).imp_right
      fun a P l z => a P (l.trans (bound_A_jR_ge_R 70 R)) fun x e => z x (monomial_to_poly (Nat.le_add_right _ _) e)
theorem bounded_vanishing_extends {ρ : ℕ} (b : growth_param_conditions R) (c : Fintype.card κ < R) (g : complex_invariance R fun p : (κ → ℂ) × (κ → ℂ) => C p.1 p.2) (l : R * (A 70)^[R] R ≤ ρ) :
    O ⊆ equivariant_differentiability k C (B ρ) R := subset_of_truncated_vanishing_set witt_ideal alternating_form r s cn n R R ρ b c.le g l fun w _ => (rank_bounded_by_card w).trans_lt (Nat.cast_lt.2 c)

end fast_growing_bounds_algebraic.M.factorization_of_derivative
