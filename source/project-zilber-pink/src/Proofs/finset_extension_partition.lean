module

public import Proofs.flat_instance_sigma_decomposition

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_fiber_sigma
open flat_instance_indexed_norm_entropy_fiber

section marginalize_to_index
variable {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)]
  [∀ i, DecidableEq (L i)] [∀ i l, Fintype (X i l)] {i : ι} {T : (∀ l, X i l) → ℚ}
  {z : ∀ p : Σ i, L i, Option (X p.1 p.2)}

theorem t_expansion {x : ∀ l, X i l} (h0 : ∀ j l, j ≠ i → z ⟨j, l⟩ = none)
    (h : ∀ l, z ⟨i, l⟩ = some (x l)) : marginalize_to_index i T z = T x := by
  rw [marginalize_to_index, ite_eq_left h0, sum_eq_single x (fun y _ hy => ite_eq_right fun hy' => hy <|
    funext fun l => Option.some_injective _ ((hy' l).symm.trans (h l))) (by simp), ite_eq_left h]

theorem extend_by_index_nonzero_iff_eq (h : marginalize_to_index i T z ≠ 0) (p : Σ i, L i) : z p ≠ none ↔ i = p.1 := by
  classical
  unfold marginalize_to_index at h
  obtain ⟨h0, hs⟩ := ite_ne_right_iff.1 h
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨j, l⟩ := p
  refine ⟨fun hz => of_not_not fun hj => hz (h0 j l (Ne.symm hj)), ?_⟩
  rintro rfl
  simp [(ite_ne_right_iff.1 hx).1]
end marginalize_to_index

section compress
variable {A : Type} {n k : ℕ}

def supported_on_finset (P : Finset (Fin n)) (h : #P = k) (η : Fin n → Option A) (ξ : Fin k → A) : Prop :=
  (∀ i ∉ P, η i = none) ∧ ∀ j, η (P.orderEmbOfFin h j) = some (ξ j)

variable {P : Finset (Fin n)} {h : #P = k} {η η' : Fin n → Option A} {ξ index_map_2 : Fin k → A}

theorem orderEmbOfFin_surjective (h : #P = k) {i : Fin n} (hi : i ∈ P) : ∃ j, P.orderEmbOfFin h j = i := by
  rwa [← Set.mem_range, range_orderEmbOfFin]

theorem supported_on_finset.extend_iff_mem (hc : supported_on_finset P h η ξ) (i : Fin n) : η i ≠ none ↔ i ∈ P := by
  refine ⟨fun hi => of_not_not (mt (hc.1 i) hi), fun hi => ?_⟩
  obtain ⟨j, rfl⟩ := orderEmbOfFin_surjective h hi
  simp [hc.2 j]

theorem supported_on_finset.supported_on_finset_eta_unique (hc : supported_on_finset P h η ξ) (hc' : supported_on_finset P h η' ξ) : η = η' := by
  funext i
  by_cases hi : i ∈ P
  · obtain ⟨j, rfl⟩ := orderEmbOfFin_surjective h hi
    rw [hc.2, hc'.2]
  · rw [hc.1 i hi, hc'.1 i hi]

theorem supported_on_finset.supported_on_finset_xi_unique (hc : supported_on_finset P h η ξ) (hc' : supported_on_finset P h η index_map_2) : ξ = index_map_2 :=
  funext fun j => Option.some_injective _ ((hc.2 j).symm.trans (hc'.2 j))

theorem exists_extend_from_fin_k (h : #P = k) (ξ : Fin k → A) : ∃ η, supported_on_finset P h η ξ := by
  refine ⟨Function.extend (P.orderEmbOfFin h) (some ∘ ξ) fun _ => none, fun i hi => ?_,
    fun j => (P.orderEmbOfFin h).injective.extend_apply _ _ j⟩
  exact Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hi (hj ▸ orderEmbOfFin_mem P h j)

theorem exists_extend_from_option (h : #P = k) (hη : ∀ i, η i ≠ none ↔ i ∈ P) : ∃ ξ, supported_on_finset P h η ξ := by
  choose ξ hξ using fun j => Option.ne_none_iff_exists'.mp ((hη _).2 (orderEmbOfFin_mem P h j))
  exact ⟨ξ, fun i hi => of_not_not (mt (hη i).1 hi), hξ⟩

@[to_additive] theorem prod_orderEmb {R : Type} [CommMonoid R] (h : #P = k) (g : Fin n → R) :
    ∏ i ∈ P, g i = ∏ j, g (P.orderEmbOfFin h j) := by
  conv_lhs => rw [← map_orderEmbOfFin_univ P h, prod_map]
  rfl

theorem supported_on_finset.sum_over_enumeration (hc : supported_on_finset P h η ξ) (w : A → ℝ) : ∑ i, (η i).elim 0 w = ∑ j, w (ξ j) := by
  rw [← sum_subset (subset_univ P), sum_orderEmb h]
  · simp [hc.2]
  · exact fun i _ hi => by simp [hc.1 i hi]
end compress

variable {M : Type} [Fintype M] {n : ℕ} (Y : M → flat_instance_indexed_norm_entropy_fiber)

open Classical in
def box_sum_over_finite_set (ω : Fin n → M) (m : M) : Finset (Fin n) := {i | ω i = m}

omit [Fintype M] in
theorem mem_filter_iff_eq {ω : Fin n → M} {m : M} {i : Fin n} : i ∈ box_sum_over_finite_set ω m ↔ ω i = m := by
  simp [box_sum_over_finite_set]

variable {ω : Fin n → M} {k : M → ℕ} (h : ∀ m, #(box_sum_over_finite_set ω m) = k m)
  {η : ∀ p : Σ m, (Y m).V, Fin n → Option ((Y p.1).X p.2)}
  {ξ : ∀ p : Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc : ∀ p, supported_on_finset (box_sum_over_finite_set ω p.1) (h p.1) (η p) (ξ p))
include hc

theorem prod_T_eq_T_of_pow : ∏ i, marginalize_to_index (X := fun m => (Y m).X) (ω i) (Y (ω i)).T (fun p => η p i) =
    (iInf_mem_x fun m => pow (Y m) (k m)).T ξ := by
  classical
  rw [← prod_fiberwise univ ω]
  refine prod_congr rfl fun m _ => ?_
  change ∏ i ∈ box_sum_over_finite_set ω m, _ = _
  rw [prod_congr rfl fun i hi => by rw [mem_filter_iff_eq.1 hi], prod_orderEmb (h m)]
  refine prod_congr rfl fun j _ =>
    t_expansion (fun m' l hm => (hc ⟨m', l⟩).1 _ ?_) fun l => (hc ⟨m, l⟩).2 j
  rw [mem_filter_iff_eq, mem_filter_iff_eq.1 (orderEmbOfFin_mem _ (h m) j)]
  exact fun e => hm e.symm

theorem sum_weight_eq_weight_of_pow : ∑ i, ((Y (ω i)).w_is_grade_zero + ∑ p : Σ m, (Y m).V, (η p i).elim 0 ((Y p.1).wt p.2)) =
    (iInf_mem_x fun m => pow (Y m) (k m)).step_integral ξ := by
  rw [sum_add_distrib, add_comm]
  refine congrArg₂ (· + ·) (sum_comm.trans (sum_congr rfl fun p _ => (hc p).sum_over_enumeration _)) ?_
  refine (fiber_count_sum_reindexing id ω fun m => (Y m).w_is_grade_zero).trans (sum_congr rfl fun m _ => ?_)
  rw [mul_comm, show finsupp_of_tuple id ω m = k m from h m]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_fiber_sigma
