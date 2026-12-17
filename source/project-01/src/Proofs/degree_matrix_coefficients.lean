import Proofs.diophantine_axiom_framework

set_option autoImplicit false
noncomputable section
open MvPolynomial Equiv Function
namespace ideal_saturation_main_theorems
namespace completion_graph_closure
variable {s N : ℕ} {L : Type} [Field L]

theorem mv_poly_zero_coeff {σ R : Type} [CommRing R] (m : σ →₀ ℕ) : (0 : MvPolynomial σ R).coeff m = 0 := rfl
theorem mv_poly_add_coeff {σ R : Type} [CommRing R] (m : σ →₀ ℕ) (p q : MvPolynomial σ R) : (p + q).coeff m = p.coeff m + q.coeff m := by simp
abbrev bounded_poly_property (s N : ℕ) : Type := Fin (s + 1) → Fin N →₀ ℕ
def block_map (α : bounded_poly_property s N) : tree_node_tree_pullback_submodule s N →₀ ℕ := Finsupp.equivFunOnFinite.symm fun q => α q.1 q.2
def drop_prefix_x (α : bounded_poly_property s N) : Fin s × Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm fun q => α q.1.succ q.2
theorem degree_matrix_surjective (γ : tree_node_tree_pullback_submodule s N →₀ ℕ) : ∃ α, block_map α = γ :=
  ⟨fun l => Finsupp.equivFunOnFinite.symm fun i => γ (l, i), Finsupp.ext fun _ => rfl⟩
theorem degree_matrix_injectivity_criterion (α α' : bounded_poly_property s N) : block_map α = block_map α' ↔ drop_prefix_x α = drop_prefix_x α' ∧ α 0 = α' 0 :=
  ⟨fun h => ⟨Finsupp.ext fun q => DFunLike.congr_fun h (q.1.succ, q.2), Finsupp.ext fun i => DFunLike.congr_fun h (0, i)⟩,
    fun h => Finsupp.ext fun q => Fin.cases (motive := fun l => α l q.2 = α' l q.2) (DFunLike.congr_fun h.2 q.2)
      (fun l => DFunLike.congr_fun h.1 (l, q.2)) q.1⟩
def ev (F : approximate_eigen_valuation s N L) : MvPolynomial (Fin s × Fin N) (exponential_map_posdef N L) :=
  eval₂ (C.comp C) (fun q : tree_node_tree_pullback_submodule s N => Fin.cases (C (X q.2)) (fun l => X (l, q.2)) q.1) F
theorem ev_mono (α : bounded_poly_property s N) (c : L) : ev (monomial (block_map α) c) = monomial (drop_prefix_x α) (monomial (α 0) c) := by
  rw [ev, eval₂_monomial, monomial_eq, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_prod_type,
    Fin.prod_univ_succ, Fintype.prod_prod_type, map_mul, map_prod, mul_assoc]
  simp only [map_pow]
  rfl
theorem co (F : approximate_eigen_valuation s N L) (α : bounded_poly_property s N) : ((ev F).coeff (drop_prefix_x α)).coeff (α 0) = F.coeff (block_map α) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial γ c =>
    obtain ⟨β, rfl⟩ := degree_matrix_surjective γ
    rw [ev_mono, coeff_monomial, coeff_monomial]
    by_cases h : drop_prefix_x β = drop_prefix_x α
    · simp only [if_pos h, coeff_monomial, degree_matrix_injectivity_criterion, h, true_and, if_true]
    · simp only [degree_matrix_injectivity_criterion, h, false_and, if_false, mv_poly_zero_coeff]
  | add p q a b => rw [show ev (p + q) = ev p + ev q from eval₂_add _ _, mv_poly_add_coeff, mv_poly_add_coeff, mv_poly_add_coeff, a, b]

def vanishing_ideal_cone_geometry (T : bounded_poly_property s N → L) : Prop := ∀ α (π : Perm (Fin (s + 1))), T (α ∘ π) = ((Perm.sign π : ℤ) : L) * T α
def quasi_norm_structure (V : Submodule L (exponential_map_posdef N L)) (T : bounded_poly_property s N → L) (l : Fin (s + 1)) : Prop := ∀ α, ∃ f ∈ V, ∀ a, f.coeff a = T (update α l a)

theorem forall_from_sigma_predicate {F : approximate_eigen_valuation s N L} (h : ∀ π : Perm (Fin (s + 1)), rename (Prod.map π id) F = Perm.sign π • F) : vanishing_ideal_cone_geometry fun α => F.coeff (block_map α) := by
  intro α π
  have i : Injective (Prod.map π id : tree_node_tree_pullback_submodule s N → tree_node_tree_pullback_submodule s N) := π.injective.prodMap injective_id
  have e : (block_map (α ∘ π)).mapDomain (Prod.map π id) = block_map α := Finsupp.ext fun q => by
    obtain ⟨l, j⟩ := q
    obtain ⟨l, rfl⟩ := π.surjective l
    exact Finsupp.mapDomain_apply_of_injective i (block_map (α ∘ π)) (l, j)
  have := coeff_rename_mapDomain _ i F (block_map (α ∘ π))
  rw [e, h] at this
  show F.coeff _ = _ * F.coeff _
  rw [← this]
  rcases Int.units_eq_one_or (Perm.sign π) with k | k <;> simp [k]
theorem submodule_contains_coefficients {d : ℕ} {F : approximate_eigen_valuation s N L} (m : support_bounded_by_degree_ideal_saturation_main_theorems d F) {V : Submodule L (exponential_map_posdef N L)} (h : ∀ β, logHeight_sum_bound d F β ∈ V) :
    quasi_norm_structure V (fun α => F.coeff (block_map α)) 0 := fun α => by
  have e : ∀ a, ((ev F).coeff (drop_prefix_x α)).coeff a = F.coeff (block_map (update α 0 a)) := fun a => by
    have t : drop_prefix_x (update α 0 a) = drop_prefix_x α := Finsupp.ext fun q => DFunLike.congr_fun (update_of_ne (Fin.succ_ne_zero q.1) a α) q.2
    rw [← co, t, update_self]
  refine ⟨_, ?_, e⟩
  by_cases z : (ev F).coeff (drop_prefix_x α) = 0
  · rw [z]; exact zero_mem _
  obtain ⟨a, ha⟩ := ne_zero_iff.1 z
  rw [e] at ha
  have k := (Finset.mem_filter.1 (m (mem_support_iff.2 ha))).2
  refine h ⟨drop_prefix_x α, Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩⟩
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun l _ => (show ∑ i, drop_prefix_x α (l, i) = d from (Finset.sum_congr rfl fun i _ =>
    (DFunLike.congr_fun (update_of_ne (Fin.succ_ne_zero l) a α) i).symm).trans (k l.succ))]
  simp
variable {V : Submodule L (exponential_map_posdef N L)} {T : bounded_poly_property s N → L}
theorem fin_prod_equiv_pair (a : vanishing_ideal_cone_geometry T) (h : quasi_norm_structure V T 0) (l : Fin (s + 1)) : quasi_norm_structure V T l := fun α => by
  obtain ⟨f, hf, e⟩ := h (α ∘ swap 0 l)
  refine ⟨_, V.smul_mem ((Perm.sign (swap 0 l) : ℤ) : L) hf, fun x => ?_⟩
  rw [coeff_smul, e, smul_eq_mul, ← a]
  congr 1
  funext y
  by_cases k : y = l
  · rw [k, comp_apply, swap_apply_right, update_self, update_self]
  · rw [update_of_ne k, comp_apply, update_of_ne fun e => k ((swap 0 l).injective (e.trans (swap_apply_right 0 l).symm)),
      comp_apply, swap_apply_self]
theorem rep [CharZero L] (a : vanishing_ideal_cone_geometry T) {α : bounded_poly_property s N} {i j : Fin (s + 1)} (e : α i = α j) (n : i ≠ j) : T α = 0 := by
  have h := a α (swap i j)
  rw [show α ∘ swap i j = α from funext (apply_swap_eq_self e), Perm.sign_swap n] at h
  have h2 : T α = -T α := h.trans (by simp)
  exact (mul_eq_zero.1 (show (2 : L) * T α = 0 by linear_combination h2)).resolve_left two_ne_zero
theorem floor_div_unique [CharZero L] (a : vanishing_ideal_cone_geometry T) (h : quasi_norm_structure V T 0) {α₀ : bounded_poly_property s N} (z : ∀ f ∈ V, (∀ j, f.coeff (α₀ j) = 0) → f = 0) (t : T α₀ = 0)
    (α : bounded_poly_property s N) : T α = 0 := by
  have : ∀ S : Finset (Fin (s + 1)), ∀ α : bounded_poly_property s N, (∀ l ∉ S, ∃ j, α l = α₀ j) → T α = 0 := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      intro α k
      choose σ hσ using fun l => k l (Finset.notMem_empty l)
      by_cases i : Injective σ
      · rw [show α = α₀ ∘ Equiv.ofBijective σ (Finite.injective_iff_bijective.1 i) from funext hσ, a, t, mul_zero]
      · obtain ⟨i, j, e, n⟩ := not_injective_iff.1 i
        exact rep a (by rw [hσ, hσ, e]) n
    | insert l S _ ih =>
      intro α k
      obtain ⟨f, hf, e⟩ := fin_prod_equiv_pair a h l α
      have := z f hf fun j => (e _).trans (ih _ fun l' n => by
        by_cases c : l' = l
        · exact ⟨j, by rw [c, update_self]⟩
        · rw [update_of_ne c]
          exact k l' fun m => (Finset.mem_insert.1 m).elim c n)
      rw [← update_eq_self l α, ← e, this, mv_poly_zero_coeff]
  exact this Finset.univ α fun l n => (n (Finset.mem_univ l)).elim
theorem bound_span [FiniteDimensional L V] (r : Module.finrank L V ≤ s + 1) {α₀ : bounded_poly_property s N} {G : Fin (s + 1) → exponential_map_posdef N L} (m : ∀ j, G j ∈ V)
    {t : Fin (s + 1) → L} (t0 : ∀ j, t j ≠ 0) (e : ∀ j l, (G j).coeff (α₀ l) = if j = l then t j else 0) :
    Submodule.span L (Set.range G) = V ∧ ∀ f ∈ V, (∀ j, f.coeff (α₀ j) = 0) → f = 0 := by
  have c : ∀ g : Fin (s + 1) → L, (∀ l, (∑ j, g j • G j).coeff (α₀ l) = 0) → ∀ l, g l = 0 := fun g h l => by
    have := h l
    simp only [coeff_sum, coeff_smul, e, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    exact (mul_eq_zero.1 this).resolve_right (t0 l)
  have li : LinearIndependent L G := Fintype.linearIndependent_iff.2 fun g h => c g fun l => by rw [h, mv_poly_zero_coeff]
  have q : Submodule.span L (Set.range G) = V := Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (Set.range_subset_iff.2 m))
    (by rw [finrank_span_eq_card li, Fintype.card_fin]; exact r)
  refine ⟨q, fun f hf h => ?_⟩
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 (q.ge hf)
  exact Finset.sum_eq_zero fun j _ => by rw [c g h j, zero_smul]
end completion_graph_closure
open completion_graph_closure

theorem diophantine_full_implies_decomposition_existence : diophantine_full_statement_extends_hypotheses → nonvanishing_det_condition := by
  intro K s N n d a b L _ _ F h
  have mem : ∀ f, f ∈ Submodule.span L (Set.range (logHeight_sum_bound d F)) ↔ f ∈ witt_ideal d F ∧ f.IsHomogeneous d := fun f =>
    ⟨fun m => (Submodule.span_le (p := (witt_ideal d F).restrictScalars L ⊓ homogeneousSubmodule (Fin N) L d)).2 (Set.range_subset_iff.2 fun β =>
      ⟨(K.sat N L _).1 (Ideal.subset_span ⟨β, rfl⟩), h.nice.1.1 β⟩) m, fun m => h.nice.2.2.2 f m.1 m.2⟩
  have fd := FiniteDimensional.span_of_finite L (Set.finite_range (logHeight_sum_bound d F))
  have a1 := forall_from_sigma_predicate h.alt
  have s1 := submodule_contains_coefficients h.additive_map_vanishes_on_closure (V := Submodule.span L (Set.range (logHeight_sum_bound d F))) fun β => Submodule.subset_span ⟨β, rfl⟩
  have rk := h.rank
  generalize Submodule.span L (Set.range (logHeight_sum_bound d F)) = V at mem fd s1 rk
  obtain ⟨γ, t0⟩ := ne_zero_iff.1 h.ne
  obtain ⟨α₀, rfl⟩ := degree_matrix_surjective γ
  choose G mG gb_result using fun l => fin_prod_equiv_pair a1 s1 l α₀
  have e : ∀ j l, (G j).coeff (α₀ l) = if j = l then F.coeff (block_map α₀) else 0 := fun j l => by
    rw [gb_result]
    split_ifs with c
    · rw [c, update_eq_self]
    · exact rep a1 (by rw [update_self, update_of_ne (Ne.symm c)]) c
  obtain ⟨q, z⟩ := bound_span rk mG (fun _ => t0) e
  obtain ⟨p1, p2, main_composite_result_height_bounds, -, primrec2_const_second, hecke_Hv_satisfies_condition, -⟩ := K.matrix_determinant_polynomial_ideal_saturation_main_theorems s N d L G fun j => ((mem _).1 (mG j)).2
  have a2 := forall_from_sigma_predicate p2
  have s2 := submodule_contains_coefficients p1 (V := V) fun β => q.le (main_composite_result_height_bounds β)
  have u := floor_div_unique (T := fun α => F.coeff (block_map α₀) * (matrix_determinant_polynomial_ideal_saturation_main_theorems G).coeff (block_map α) - (matrix_determinant_polynomial_ideal_saturation_main_theorems G).coeff (block_map α₀) * F.coeff (block_map α))
    (fun α π => by have x := a1 α π; have y := a2 α π; beta_reduce at x y ⊢; rw [x, y]; ring)
    (fun α => by
      obtain ⟨f, hf, x⟩ := s1 α
      obtain ⟨g, hg, y⟩ := s2 α
      exact ⟨_, sub_mem (V.smul_mem (F.coeff (block_map α₀)) hg) (V.smul_mem ((matrix_determinant_polynomial_ideal_saturation_main_theorems G).coeff (block_map α₀)) hf), fun a => by
        rw [coeff_sub, coeff_smul, coeff_smul, x, y]; rfl⟩) z (by ring)
  have t1 : (matrix_determinant_polynomial_ideal_saturation_main_theorems G).coeff (block_map α₀) ≠ 0 := fun k => by
    obtain ⟨γ, hγ⟩ := primrec2_const_second α₀
    obtain ⟨β, rfl⟩ := degree_matrix_surjective γ
    have := u β
    rw [show (Matrix.of fun j l => (G j).coeff (α₀ l)) = Matrix.diagonal fun _ => F.coeff (block_map α₀) from Matrix.ext e, Matrix.det_diagonal] at hγ
    rw [k, zero_mul, sub_zero, hγ] at this
    exact mul_ne_zero t0 (Finset.prod_ne_zero_iff.2 fun _ _ => t0) this
  obtain ⟨c, c0, c1⟩ : ∃ c : Fin (s + 1) → L, (∀ j, c j ≠ 0) ∧ ∏ j, c j = F.coeff (block_map α₀) / (matrix_determinant_polynomial_ideal_saturation_main_theorems G).coeff (block_map α₀) :=
    ⟨Fin.cons (F.coeff (block_map α₀) / (matrix_determinant_polynomial_ideal_saturation_main_theorems G).coeff (block_map α₀)) fun _ => 1, Fin.cases (div_ne_zero t0 t1) fun _ => one_ne_zero,
      by simp [Fin.prod_univ_succ]⟩
  have p := hecke_Hv_satisfies_condition (Matrix.diagonal c)
  simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.det_diagonal, c1] at p
  refine ⟨fun j => c j • G j, MvPolynomial.ext _ _ fun γ => ?_, fun f => ?_⟩
  · obtain ⟨β, rfl⟩ := degree_matrix_surjective γ
    rw [p, coeff_C_mul, div_mul_eq_mul_div, eq_div_iff t1]
    linear_combination -(u β)
  · rw [(bound_span rk (fun j => V.smul_mem (c j) (mG j)) (fun j => mul_ne_zero (c0 j) t0) fun j l => by
      rw [coeff_smul, e, smul_eq_mul, mul_ite, mul_zero]).1]
    exact mem f
end ideal_saturation_main_theorems
