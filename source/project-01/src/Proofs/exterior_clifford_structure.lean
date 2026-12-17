import Mathlib

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.spectral_sl2_analytic.ideal_dimension_formula
open Module Complex
open scoped ComplexConjugate

section lists
variable {W A : Type} [AddCommGroup W] [Module ℂ W] [Ring A] [Module ℂ A] {f : W →ₗ[ℂ] A}
theorem swap (h : ∀ x, f x * f x = 0) (x y : W) : f x * f y + f y * f x = 0 := by
  have := h (x + y)
  rwa [map_add, add_mul, mul_add, mul_add, h, h, zero_add, add_zero] at this
theorem square_zero_left_product_zero (h : ∀ x, f x * f x = 0) {x : W} (l : List W) (m : x ∈ l) : f x * (l.map f).prod = 0 := by
  induction l with
  | nil => exact absurd m List.not_mem_nil
  | cons y l ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    rcases List.mem_cons.1 m with rfl | m
    · rw [h, zero_mul]
    · rw [eq_neg_of_add_eq_zero_left (swap h x y), neg_mul, mul_assoc, ih m, mul_zero, neg_zero]
theorem square_zero_right_product_zero (h : ∀ x, f x * f x = 0) {x : W} (l : List W) (m : x ∈ l) : (l.map f).reverse.prod * f x = 0 := by
  induction l with
  | nil => exact absurd m List.not_mem_nil
  | cons y l ih =>
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, mul_assoc]
    rcases List.mem_cons.1 m with rfl | m
    · rw [h, mul_zero]
    · rw [eq_neg_of_add_eq_zero_left (swap h y x), mul_neg, ← mul_assoc, ih m, zero_mul, neg_zero]
end lists

variable {W V : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]

structure exterior_clifford_module_structure (e : W →ₗ[ℂ] End ℂ V) (c : Dual ℂ W →ₗ[ℂ] End ℂ V) (o : V) : Prop where
  e_anticommutation : ∀ x, e x * e x = 0
  cc : ∀ d, c d * c d = 0
  aeval_tower_composition_algebra_tower_analytic_eval : ∀ d x u, c d (e x u) = d x • u - e x (c d u)
  co : ∀ d, c d o = 0
  cyc : ∀ S : Submodule ℂ V, o ∈ S → (∀ x, ∀ u ∈ S, e x u ∈ S) → S = ⊤
  univ : ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (f : W →ₗ[ℂ] End ℂ M), (∀ x, f x * f x = 0) → ∀ m,
    ∃ F : V →ₗ[ℂ] M, F o = m ∧ ∀ x u, F (e x u) = f x (F u)

theorem lift_to_extended_index : exterior_clifford_module_structure (LinearMap.mul ℂ (ExteriorAlgebra ℂ W) ∘ₗ ExteriorAlgebra.ι ℂ) (CliffordAlgebra.contractLeft (Q := 0)) 1 where
  e_anticommutation x := LinearMap.ext fun u => by
    change ExteriorAlgebra.ι ℂ x * (ExteriorAlgebra.ι ℂ x * u) = 0
    rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
  cc d := LinearMap.ext fun u => CliffordAlgebra.contractLeft_contractLeft d u
  aeval_tower_composition_algebra_tower_analytic_eval d x u := CliffordAlgebra.contractLeft_ι_mul d x u
  co d := CliffordAlgebra.contractLeft_one _ d
  cyc S h1 h := Submodule.eq_top_iff'.2 fun u => by
    induction u using CliffordAlgebra.left_induction with
    | algebraMap r => rw [Algebra.algebraMap_eq_smul_one]; exact S.smul_mem r h1
    | add x y hx hy => exact S.add_mem hx hy
    | ι_mul x m hx => exact h _ _ hx
  univ M _ _ f hf m := ⟨LinearMap.applyₗ m ∘ₗ (ExteriorAlgebra.lift ℂ ⟨f, hf⟩).toLinearMap, by simp, fun x u => by
    change ExteriorAlgebra.lift ℂ ⟨f, hf⟩ (ExteriorAlgebra.ι ℂ x * u) m = f x (ExteriorAlgebra.lift ℂ ⟨f, hf⟩ u m)
    rw [map_mul, ExteriorAlgebra.lift_ι_apply]
    rfl⟩

variable {e : W →ₗ[ℂ] End ℂ V} {c : Dual ℂ W →ₗ[ℂ] End ℂ V} {o : V}

theorem exterior_clifford_module_structure.move {V' : Type} [AddCommGroup V'] [Module ℂ V'] (p : exterior_clifford_module_structure e c o) (φ : V ≃ₗ[ℂ] V') :
    ∃ (e' : W →ₗ[ℂ] End ℂ V') (c' : Dual ℂ W →ₗ[ℂ] End ℂ V'), exterior_clifford_module_structure e' c' (φ o) := by
  obtain ⟨e', he⟩ : ∃ e' : W →ₗ[ℂ] End ℂ V', ∀ x u, e' x u = φ (e x (φ.symm u)) := ⟨φ.conj.toLinearMap ∘ₗ e, fun _ _ => rfl⟩
  obtain ⟨c', hc⟩ : ∃ c' : Dual ℂ W →ₗ[ℂ] End ℂ V', ∀ x u, c' x u = φ (c x (φ.symm u)) := ⟨φ.conj.toLinearMap ∘ₗ c, fun _ _ => rfl⟩
  refine ⟨e', c', fun x => LinearMap.ext fun u => ?_, fun x => LinearMap.ext fun u => ?_, fun d x u => ?_, fun d => ?_, fun S h1 h => ?_,
    fun M _ _ f hf m => ?_⟩
  · rw [End.mul_apply, he, he, φ.symm_apply_apply, ← End.mul_apply, p.e_anticommutation]
    simp
  · rw [End.mul_apply, hc, hc, φ.symm_apply_apply, ← End.mul_apply, p.cc]
    simp
  · rw [hc, he, he, hc, φ.symm_apply_apply, φ.symm_apply_apply, p.aeval_tower_composition_algebra_tower_analytic_eval, map_sub, map_smul, φ.apply_symm_apply]
  · rw [hc, φ.symm_apply_apply, p.co, map_zero]
  · have := p.cyc (S.comap φ.toLinearMap) h1 fun x u m => by
      have := h x (φ u) m
      rwa [he, φ.symm_apply_apply] at this
    refine Submodule.eq_top_iff'.2 fun u => ?_
    have k : φ (φ.symm u) ∈ S := Submodule.eq_top_iff'.1 this (φ.symm u)
    rwa [φ.apply_symm_apply] at k
  · obtain ⟨F, weighted_summable_submodule, zmod_two⟩ := p.univ M f hf m
    refine ⟨F ∘ₗ φ.symm.toLinearMap, ?_, fun x u => ?_⟩
    · change F (φ.symm (φ o)) = m
      rw [φ.symm_apply_apply, weighted_summable_submodule]
    · change F (φ.symm (e' x u)) = f x (F (φ.symm u))
      rw [he, φ.symm_apply_apply, zmod_two]

theorem make_instance (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] :
    ∃ (m : ℕ) (e : W →ₗ[ℂ] End ℂ (Fin m → ℂ)) (c : Dual ℂ W →ₗ[ℂ] End ℂ (Fin m → ℂ)) (o : Fin m → ℂ), exterior_clifford_module_structure e c o := by
  haveI : FiniteDimensional ℂ (ExteriorAlgebra ℂ W) := (finBasis ℂ W).ExteriorAlgebra.finiteDimensional_of_finite
  obtain ⟨e, c, p⟩ := (lift_to_extended_index (W := W)).move (finBasis ℂ (ExteriorAlgebra ℂ W)).equivFun
  exact ⟨_, e, c, _, p⟩

theorem exterior_clifford_module_structure.is_unit_of_is_unit_submodule (p : exterior_clifford_module_structure e c o) (P : V → Prop) (h1 : P o) (ha : ∀ u v, P u → P v → P (u + v)) (hs : ∀ (a : ℂ) u, P u → P (a • u))
    (he : ∀ x u, P u → P (e x u)) (u : V) : P u :=
  Submodule.eq_top_iff'.1 (p.cyc ⟨⟨⟨{u | P u}, fun a b => ha _ _ a b⟩, by simpa using hs 0 o h1⟩, fun a _ b => hs a _ b⟩ h1 he) u

theorem exterior_clifford_module_structure.linear_bound_13b_plus_1 (p : exterior_clifford_module_structure e c o) {d : Dual ℂ W} (m : List W) (h : ∀ x ∈ m, d x = 0) : c d ((m.map e).prod o) = 0 := by
  induction m with
  | nil => exact p.co d
  | cons y m ih =>
    rw [List.map_cons, List.prod_cons, End.mul_apply, p.aeval_tower_composition_algebra_tower_analytic_eval, h y List.mem_cons_self, ih fun x k => h x (List.mem_cons_of_mem _ k), zero_smul,
      map_zero, sub_zero]

theorem exterior_clifford_module_structure.alg_indep_elim (p : exterior_clifford_module_structure e c o) (l : List (W × Dual ℂ W)) (power_sum_product_bound : l.Pairwise fun a b => a.2 b.1 = 0) (one : ∀ a ∈ l, a.2 a.1 = 1) :
    ((l.map Prod.snd).map c).reverse.prod (((l.map Prod.fst).map e).prod o) = o := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h, power_sum_product_bound⟩ := List.pairwise_cons.1 power_sum_product_bound
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, List.prod_cons,
      End.mul_apply, End.mul_apply, p.aeval_tower_composition_algebra_tower_analytic_eval, one a List.mem_cons_self, one_smul, p.linear_bound_13b_plus_1 _ (List.forall_mem_map.2 h), map_zero, sub_zero]
    exact ih power_sum_product_bound fun b k => one b (List.mem_cons_of_mem _ k)

theorem exterior_clifford_module_structure.floor_div_unique (p : exterior_clifford_module_structure e c o) {T : V} (eT : ∀ x, e x T = 0) (L : List (Dual ℂ W)) (eval_composed_with_w_nonzero : (L.map c).reverse.prod T = o)
    (μ : V →ₗ[ℂ] ℂ) (m1 : μ T = 0) (rho_inv_mul_eq_one : ∀ d u, μ (c d u) = 0) (u : V) : μ u = 0 := by
  obtain ⟨S, hT, hc, extended_model⟩ : ∃ S : Submodule ℂ V, T ∈ S ∧ (∀ d, ∀ u ∈ S, c d u ∈ S) ∧
      ∀ S' : Submodule ℂ V, T ∈ S' → (∀ d, ∀ u ∈ S', c d u ∈ S') → S ≤ S' :=
    ⟨sInf {S | T ∈ S ∧ ∀ d, ∀ u ∈ S, c d u ∈ S}, Submodule.mem_sInf.2 fun _ h => h.1,
      fun d u m => Submodule.mem_sInf.2 fun S h => h.2 d u (Submodule.mem_sInf.1 m S h), fun _ a b => sInf_le ⟨a, b⟩⟩
  have pr : ∀ L : List (Dual ℂ W), ∀ u ∈ S, (L.map c).reverse.prod u ∈ S := fun L => by
    induction L with
    | nil => exact fun u m => m
    | cons d L ih =>
      intro u m
      rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, End.mul_apply]
      exact ih _ (hc d u m)
  have st : ∀ x, S ≤ S ⊓ S.comap (e x) := fun x => extended_model _ ⟨hT, by
      change e x T ∈ S
      rw [eT]
      exact S.zero_mem⟩ fun d u m => ⟨hc d u m.1, by
      change e x (c d u) ∈ S
      rw [eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 (p.aeval_tower_composition_algebra_tower_analytic_eval d x u))]
      exact S.sub_mem (S.smul_mem _ m.1) (hc d _ m.2)⟩
  have top := p.cyc S (eval_composed_with_w_nonzero ▸ pr L T hT) fun x u m => (st x m).2
  exact extended_model (LinearMap.ker μ) m1 (fun d u _ => rho_inv_mul_eq_one d u) (Submodule.eq_top_iff'.1 top u)

theorem exterior_clifford_module_structure.eval_2 (p : exterior_clifford_module_structure e c o) (κ : W →ₗ⋆[ℂ] W) (τ : V →ₗ[ℂ] ℂ) :
    ∃ q : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ, (∀ u, q o u = conj (τ u)) ∧ ∀ x v u, q (e x v) u = q v (e (κ x) u) := by
  obtain ⟨f, hf⟩ : ∃ f : W →ₗ[ℂ] End ℂ (V →ₗ⋆[ℂ] ℂ), ∀ x φ u, f x φ u = φ (e (κ x) u) :=
    ⟨{ toFun := fun x => { toFun := fun φ => φ ∘ₛₗ e (κ x), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
       map_add' := fun x y => LinearMap.ext fun φ => LinearMap.ext fun u => by
        change φ (e (κ (x + y)) u) = φ (e (κ x) u) + φ (e (κ y) u)
        rw [map_add, map_add, LinearMap.add_apply, map_add]
       map_smul' := fun a x => LinearMap.ext fun φ => LinearMap.ext fun u => by
        change φ (e (κ (a • x)) u) = a • φ (e (κ x) u)
        rw [LinearMap.map_smulₛₗ κ, map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ φ, conj_conj] }, fun _ _ _ => rfl⟩
  obtain ⟨F, weighted_summable_submodule, zmod_two⟩ := p.univ _ f (fun x => LinearMap.ext fun φ => LinearMap.ext fun u => by
    rw [End.mul_apply, hf, hf, ← End.mul_apply, p.e_anticommutation]
    simp) ((starRingEnd ℂ).toSemilinearMap ∘ₛₗ τ)
  exact ⟨F, fun u => by rw [weighted_summable_submodule]; rfl, fun x v u => by rw [zmod_two, hf]⟩

theorem exterior_clifford_module_structure.swap_properties (p : exterior_clifford_module_structure e c o) (κ : W →ₗ⋆[ℂ] W) (hκ : ∀ x, κ (κ x) = x) (l : List (W × Dual ℂ W)) (m : List W)
    (hl : l.map Prod.fst = (m.map κ).reverse ++ m) (power_sum_product_bound : l.Pairwise fun a b => a.2 b.1 = 0) (one : ∀ a ∈ l, a.2 a.1 = 1)
    (s1 : ∀ x, x ∈ Submodule.span ℂ {x | x ∈ l.map Prod.fst}) (s2 : ∀ d, d ∈ Submodule.span ℂ {d | d ∈ l.map Prod.snd}) :
    ∃ q : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ, (∀ x v u, q (e x v) u = q v (e (κ x) u)) ∧
      (∀ d d' : Dual ℂ W, (∀ x, d' x = conj (d (κ x))) → ∀ v u, q v (c d u) = q (c d' v) u) ∧ (∀ v u, conj (q v u) = q u v) ∧
      q ((m.map e).prod o) ((m.map e).prod o) = 1 := by
  obtain ⟨ε, h_radius_3, -⟩ := p.univ ℂ 0 (fun _ => by simp) 1
  have eval_composed_with_w_nonzero := p.alg_indep_elim l power_sum_product_bound one
  have eT : ∀ x, e x * ((l.map Prod.fst).map e).prod = 0 := fun x => by
    induction s1 x using Submodule.span_induction with
    | mem y k => exact square_zero_left_product_zero p.e_anticommutation _ k
    | zero => rw [map_zero, zero_mul]
    | add y z _ _ a b => rw [map_add, add_mul, a, b, add_zero]
    | smul a y _ b => rw [map_smul, smul_mul_assoc, b, smul_zero]
  have Dc : ∀ d, ((l.map Prod.snd).map c).reverse.prod * c d = 0 := fun x => by
    induction s2 x using Submodule.span_induction with
    | mem y k => exact square_zero_right_product_zero p.cc _ k
    | zero => rw [map_zero, mul_zero]
    | add y z _ _ a b => rw [map_add, mul_add, a, b, add_zero]
    | smul a y _ b => rw [map_smul, mul_smul_comm, b, smul_zero]
  have un := p.floor_div_unique (T := ((l.map Prod.fst).map e).prod o) (fun x => by rw [← End.mul_apply, eT]; rfl) _ eval_composed_with_w_nonzero
  obtain ⟨τ, t1, t2⟩ : ∃ τ : V →ₗ[ℂ] ℂ, τ (((l.map Prod.fst).map e).prod o) = 1 ∧ ∀ d u, τ (c d u) = 0 :=
    ⟨ε ∘ₗ ((l.map Prod.snd).map c).reverse.prod, by rw [LinearMap.comp_apply, eval_composed_with_w_nonzero, h_radius_3], fun d u => by
      rw [LinearMap.comp_apply, ← End.mul_apply, Dc]
      simp⟩
  rw [hl, List.map_append, List.prod_append, End.mul_apply] at un t1
  obtain ⟨q, field_extension_valuation_closure, existence_of_t_and_pi⟩ := p.eval_2 κ τ
  have ev_negation_identity : ∀ d d' : Dual ℂ W, (∀ x, d' x = conj (d (κ x))) → ∀ v u, q v (c d u) = q (c d' v) u := fun d d' h =>
    p.is_unit_of_is_unit_submodule _ (fun u => by rw [field_extension_valuation_closure, t2, p.co, map_zero, map_zero]; rfl) (fun v w a b u => by simp only [map_add, LinearMap.add_apply, a, b])
      (fun a v b u => by simp only [map_smul, LinearMap.smul_apply, b]) fun x v a u => by
      rw [existence_of_t_and_pi, eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 (p.aeval_tower_composition_algebra_tower_analytic_eval d (κ x) u)), map_sub, LinearMap.map_smulₛₗ, a, p.aeval_tower_composition_algebra_tower_analytic_eval, map_sub, map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply, existence_of_t_and_pi, h]
  have mv : ∀ (m : List W) v u, q ((m.map e).prod v) u = q v (((m.map κ).reverse.map e).prod u) := fun m v => by
    induction m with
    | nil => exact fun _ => rfl
    | cons y m ih =>
      intro u
      rw [List.map_cons, List.prod_cons, End.mul_apply, existence_of_t_and_pi, ih, List.map_cons, List.reverse_cons, List.map_append, List.prod_append,
        List.map_singleton, List.prod_singleton, End.mul_apply]
  have tt : q ((m.map e).prod o) ((m.map e).prod o) = 1 := by rw [mv, field_extension_valuation_closure, t1, map_one]
  have mm : (((m.map κ).reverse).map κ).reverse = m := by
    rw [List.map_reverse, List.reverse_reverse, List.map_map]
    exact List.map_id'' hκ m
  have existence_of_z_v_t_pi : ∀ u, q u o - τ u = 0 := un (q.flip o - τ) (by
      change q _ o - τ _ = 0
      rw [t1, mv, mm, tt, sub_self]) fun d' u => by
    change q _ o - τ _ = 0
    rw [t2, ← ev_negation_identity { toFun := fun x => conj (d' (κ x))
                                     map_add' := fun x y => by rw [map_add, map_add, map_add]
                                     map_smul' := fun a x => by rw [LinearMap.map_smulₛₗ κ, map_smul, smul_eq_mul, map_mul, conj_conj]; rfl } d'
      (fun x => by
        change _ = conj (conj (d' (κ (κ x))))
        rw [conj_conj, hκ]), p.co, map_zero, sub_zero]
  refine ⟨q, existence_of_t_and_pi, ev_negation_identity, p.is_unit_of_is_unit_submodule _ (fun u => ?_) (fun v w a b u => ?_) (fun a v b u => ?_) fun x v a u => ?_, tt⟩
  · rw [field_extension_valuation_closure, conj_conj, sub_eq_zero.1 (existence_of_z_v_t_pi u)]
  · rw [map_add, LinearMap.add_apply, map_add, a, b, map_add]
  · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, b, LinearMap.map_smulₛₗ, smul_eq_mul]
  · rw [existence_of_t_and_pi, a, existence_of_t_and_pi, hκ]

theorem exterior_clifford_module_structure.extend_derivations_to_adjoin (p : exterior_clifford_module_structure e c o) (κ : W →ₗ⋆[ℂ] W) (hκ : ∀ x, κ (κ x) = x) {n : ℕ} (a : Fin n → W) (α β : Fin n → Dual ℂ W)
    (h1 : ∀ j k, α j (a k) = if k = j then 1 else 0) (h2 : ∀ j k, β j (κ (a k)) = if k = j then 1 else 0) (h3 : ∀ j k, β j (a k) = 0)
    (dec : ∀ x, x = ∑ j, (α j x • a j + β j x • κ (a j))) :
    ∃ q : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ, (∀ x v u, q (e x v) u = q v (e (κ x) u)) ∧
      (∀ d d' : Dual ℂ W, (∀ x, d' x = conj (d (κ x))) → ∀ v u, q v (c d u) = q (c d' v) u) ∧ (∀ v u, conj (q v u) = q u v) ∧
      q (((List.ofFn a).map e).prod o) (((List.ofFn a).map e).prod o) = 1 := by
  have m1 : ∀ j, (a j, α j) ∈ (List.ofFn fun j => (κ (a j), β j)).reverse ++ List.ofFn fun j => (a j, α j) := fun j =>
    List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩)
  have rho_inv_mul_eq_one : ∀ j, (κ (a j), β j) ∈ (List.ofFn fun j => (κ (a j), β j)).reverse ++ List.ofFn fun j => (a j, α j) := fun j =>
    List.mem_append_left _ (List.mem_reverse.2 (List.mem_ofFn.2 ⟨j, rfl⟩))
  refine p.swap_properties κ hκ ((List.ofFn fun j => (κ (a j), β j)).reverse ++ List.ofFn fun j => (a j, α j)) _ ?_ ?_ (fun x k => ?_) (fun x => ?_) fun d => ?_
  · rw [List.map_append, List.map_reverse, List.map_ofFn, List.map_ofFn, List.map_ofFn]
    rfl
  · refine List.pairwise_append.2 ⟨List.pairwise_reverse.2 (List.pairwise_ofFn.2 fun j k t => ?_), List.pairwise_ofFn.2 fun j k t => ?_,
      fun x s y t => ?_⟩
    · exact (h2 k j).trans (if_neg t.ne)
    · exact (h1 j k).trans (if_neg t.ne')
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 s)
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 t
      exact h3 j k
  · rcases List.mem_append.1 k with k | k
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 k)
      exact (h2 j j).trans (if_pos rfl)
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 k
      exact (h1 j j).trans (if_pos rfl)
  · rw [dec x]
    exact Submodule.sum_mem _ fun j _ => add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_map.2 ⟨_, m1 j, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_map.2 ⟨_, rho_inv_mul_eq_one j, rfl⟩)))
  · have : d = ∑ j, (d (a j) • α j + d (κ (a j)) • β j) := LinearMap.ext fun x => by
      conv_lhs => rw [dec x]
      simp only [map_sum, map_add, map_smul, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_map.2 ⟨_, m1 j, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_map.2 ⟨_, rho_inv_mul_eq_one j, rfl⟩)))

theorem split {n : ℕ} (ξ : (Fin n → ℂ) →L[ℝ] ℂ) (y : Fin n → ℂ) :
    ξ y = ∑ j, ((1 / 2 * (ξ (Pi.single j 1) - I * ξ (Pi.single j I))) * y j + (1 / 2 * (ξ (Pi.single j 1) + I * ξ (Pi.single j I))) * conj (y j)) := by
  have h : y = ∑ j, ((y j).re • (Pi.single j 1 : Fin n → ℂ) + (y j).im • (Pi.single j I : Fin n → ℂ)) := by
    conv_lhs => rw [← Finset.univ_sum_single y]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Pi.single_smul', ← Pi.single_smul', ← Pi.single_add, real_smul, real_smul, mul_one, re_add_im]
  conv_lhs => rw [h]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, map_smul, map_smul, real_smul, real_smul]
  have k : conj (y j) = (y j).re - (y j).im * I := Complex.ext (by simp) (by simp)
  have k' := re_add_im (y j)
  rw [k]
  generalize ((y j).re : ℂ) = r at k' ⊢
  generalize ((y j).im : ℂ) = s at k' ⊢
  rw [← k']
  linear_combination (ξ (Pi.single j I) * s) * I_mul_I

theorem matrix_content {m : ℕ} (q : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) →ₗ⋆[ℂ] ℂ) :
    ∃ Q : (Fin m → ℂ) →L⋆[ℂ] (Fin m → ℂ) →L[ℂ] ℂ, ∀ u v, Q u v = q v u := by
  obtain ⟨Q, hQ⟩ : ∃ Q : (Fin m → ℂ) →ₗ⋆[ℂ] (Fin m → ℂ) →L[ℂ] ℂ, ∀ u v, Q u v = q v u :=
    ⟨(LinearMap.toContinuousLinearMap : ((Fin m → ℂ) →ₗ[ℂ] ℂ) ≃ₗ[ℂ] _).toLinearMap ∘ₛₗ q.flip, fun _ _ => rfl⟩
  have k : Continuous Q := LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ)
    { toFun := Q, map_add' := map_add Q, map_smul' := fun r u => by
        rw [← Complex.coe_smul, LinearMap.map_smulₛₗ, conj_ofReal, RingHom.id_apply, Complex.coe_smul] }
  exact ⟨⟨Q, k⟩, hQ⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic.ideal_dimension_formula
