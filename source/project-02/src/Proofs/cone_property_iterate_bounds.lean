import Proofs.cone_system_height
import Proofs.place_height_cone_fundamentals
import Proofs.poly_coefficient_norms

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem iterate_growth_bound_growing_function_iteration_bounds {G : ℕ → ℕ} (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (k b : ℕ) : b + k ≤ G^[k] b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h1 : G^[k] b + 2 ≤ (G^[k] b + 2) ^ (G^[k] b + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 (G^[k] b)
    omega

private theorem iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact le_trans (Nat.le_add_right _ _) (iterate_growth_bound_growing_function_iteration_bounds hG c _)

private theorem altered_independence_weakening {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : bounded_algebraic_dependence e t) : bounded_algebraic_dependence e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, (bounded_poly_closure_properties_holds σ σ e e' H H).1 h hb, hz⟩

private theorem cone_empty_index_neg (e : ℕ) {F : Type} [Field F] [CharZero F] (t : Fin 0 → F) :
    ¬ bounded_algebraic_dependence e t := by
  rintro ⟨H, hH, -, hz⟩
  rw [H.eq_C_of_isEmpty, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_eq_zero] at hz
  exact hH (by rw [H.eq_C_of_isEmpty, hz, C_0])

private theorem nonincreasing_nat_stabilizes {r : ℕ → ℕ} {N : ℕ} (hr : ∀ i, r (i + 1) ≤ r i) (h0 : r 0 ≤ N) :
    ∃ i ≤ N, r (i + 1) = r i := by
  by_contra hc
  push Not at hc
  have key : ∀ i ≤ N + 1, r i + i ≤ r 0 := by
    intro i
    induction i with
    | zero => simp
    | succ k ih =>
      intro hk
      have := hc k (by omega)
      have := hr k
      have := ih (by omega)
      omega
  have := key (N + 1) le_rfl
  omega

private theorem iterate_growth_lower_bound_cone_fundamental_theory_3 {G : ℕ → ℕ} (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (g : ℕ) : 100 * (g + 100) ≤ G^[99] g := by
  have hx : g + 98 ≤ G^[98] g := iterate_growth_bound_growing_function_iteration_bounds hG 98 g
  rw [Function.iterate_succ_apply']
  set x := G^[98] g
  have h1 : (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (x + 2) ^ (x + 2) ≤ G x := hG.2 x
  nlinarith

private theorem cone_composition_index_map {s n N : ℕ} (hs : 2 ≤ s) {F : Type} [Field F] (y : Fin N → F) (T : Fin n → Fin N)
    (p : Fin N) (j : Fin n) (hj : T j = p) : bounded_dependence_with_constant s (y ∘ T) (y p) := by
  refine ⟨X none - X (some j), ?_, ?_, ?_⟩
  · rw [sub_ne_zero]
    intro h
    exact Option.some_ne_none j (X_injective h).symm
  · have hA := bounded_poly_closure_properties_holds (Option (Fin n)) (Option (Fin n)) 1 s (X none) (-X (some j))
    have hB := bounded_poly_closure_properties_holds (Option (Fin n)) (Option (Fin n)) 1 s (X (some j)) 0
    have h2 : bounded_height_number_field_structure (1 + 1) (X none + -X (some j) : MvPolynomial (Option (Fin n)) ℤ) :=
      hA.2.2.2.2.2.1 (hA.2.2.1 none) (hB.2.2.2.2.1 (hB.2.2.1 (some j)))
    rw [← sub_eq_add_neg] at h2
    exact (bounded_poly_closure_properties_holds (Option (Fin n)) (Option (Fin n)) 2 s _ 0).1 hs h2
  · simp [hj]

private theorem cone_cons_decomposition {s n N : ℕ} {F : Type} [Field F] (y : Fin N → F)
    (T : Fin n → Fin N) (p : Fin N) (h : bounded_algebraic_dependence s (y ∘ Fin.cons p T)) : bounded_dependence_with_constant s (y ∘ T) (y p) := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hinj : Function.Injective (Fin.cons none some : Fin (n + 1) → Option (Fin n)) :=
    Fin.cons_injective_iff.2 ⟨by simp, Option.some_injective _⟩
  refine ⟨rename (Fin.cons none some) H, ?_, ?_, ?_⟩
  · exact fun h0 => hH (rename_injective _ hinj (by rw [h0, map_zero]))
  · exact (bounded_poly_closure_properties_holds (Fin (n + 1)) (Option (Fin n)) s s H H).2.2.2.2.2.2.2.2.2.1 hb (Fin.cons none some)
  · have hcomp : (fun o : Option (Fin n) => o.elim (y p) (y ∘ T)) ∘ Fin.cons none some = y ∘ Fin.cons p T := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j <;> simp
    rw [aeval_rename, hcomp]
    exact hz

theorem cone_main_theorem_cone_fundamental_theory_5 : cone_property_3 := by
  classical
  intro G hG g N F _ _ y hN
  let e : ℕ → ℕ := fun i => G^[99 * i + 1] g
  let Free : ℕ → ℕ → Prop := fun l n => ∃ T : Fin n → Fin N, Function.Injective T ∧ ¬ bounded_algebraic_dependence l (y ∘ T)
  let r : ℕ → ℕ := fun i => Nat.findGreatest (Free (e i)) N
  have h_weak_diff : ∀ l, Free l 0 := fun l => ⟨Fin.elim0, fun a => a.elim0, cone_empty_index_neg l _⟩
  have he : ∀ i, G^[99] (e i) = e (i + 1) := by
    intro i
    simp only [e, ← Function.iterate_add_apply]
    congr 1
    ring
  have hmono : ∀ i, r (i + 1) ≤ r i := by
    intro i
    refine Nat.findGreatest_mono_left (fun n ⟨T, hT, hx⟩ => ⟨T, hT, fun hex => hx ?_⟩) N
    exact altered_independence_weakening (by rw [← he]; exact le_trans (Nat.le_add_right _ _) (iterate_growth_bound_growing_function_iteration_bounds hG 99 _)) hex
  obtain ⟨i, epsilon_bound_v2, hi⟩ := nonincreasing_nat_stabilizes hmono (Nat.findGreatest_le N)
  obtain ⟨T, hT, hx⟩ := Nat.findGreatest_spec (P := Free (e (i + 1))) (Nat.zero_le N) (h_weak_diff _)
  have pfaffian_as_determinant_of_submatrix : 2 ≤ e i := by
    have h1 : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 g
    have h3 := iterate_monotone_teichmuller_lift_construction_3 hG (i := 1) (j := 99 * i + 1) (by omega) g
    simp only [Function.iterate_one] at h3
    simp only [e]
    omega
  refine ⟨e i, r (i + 1), T, le_trans (Nat.le_add_right _ _) (iterate_growth_bound_growing_function_iteration_bounds hG _ _), Nat.findGreatest_le N, ?_, by rw [he]; exact hx, fun p => ?_⟩
  · rw [he]
    refine iterate_monotone_teichmuller_lift_construction_3 hG ?_ g
    have := iterate_growth_lower_bound_cone_fundamental_theory_3 hG g
    omega
  · by_cases hp : p ∈ Set.range T
    · obtain ⟨j, hj⟩ := hp
      exact cone_composition_index_map pfaffian_as_determinant_of_submatrix y T p j hj
    · have hinj : Function.Injective (Fin.cons p T : Fin (r (i + 1) + 1) → Fin N) :=
        Fin.cons_injective_iff.2 ⟨hp, hT⟩
      have hle : r (i + 1) + 1 ≤ N := Fin.le_of_injective _ hinj
      have hlt : r i < r (i + 1) + 1 := by omega
      have hnot : ¬ Free (e i) (r (i + 1) + 1) := Nat.findGreatest_is_greatest hlt hle
      refine cone_cons_decomposition y T p ?_
      by_contra hex
      exact hnot ⟨Fin.cons p T, hinj, hex⟩

end bounded_height_framework.height_bound_conjectures_2.Cone
