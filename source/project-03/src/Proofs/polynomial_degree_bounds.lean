module
public import Proofs.hyperbolic_graph_cover
public import Proofs.poly_degree_bounds_4

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {ι : Type} {σ : hyperbolic_graph_data} {R S : Type} [CommRing R] [CommRing S]

namespace hyperbolic_graph_data

theorem sigma_field_degree_at_least_eight (σ : hyperbolic_graph_data) : 8 ≤ σ.degree_param_map_ring_hom_group := by
  have := σ.two_le
  unfold degree_param_map_ring_hom_group
  omega

theorem poly_c_is_monic (x : σ.constraint_type_map_ring_hom_group → R) (c : σ.Γ) : (eqn_poly x c).Monic :=
  monic_polynomial_is_monic_linear_recurrence_and_polynomial_bounds _

theorem poly_c_nat_degree [Nontrivial R] (x : σ.constraint_type_map_ring_hom_group → R) (c : σ.Γ) :
    (eqn_poly x c).natDegree = σ.degree_param_map_ring_hom_group :=
  monic_polynomial_nat_degree_eq _

theorem poly_c_degree_le (x : σ.constraint_type_map_ring_hom_group → R) (c : σ.Γ) : poly_degree_le σ.degree_param_map_ring_hom_group (eqn_poly x c) :=
  has_property_linear_recurrence_and_polynomial_bounds_3 _

theorem poly_cs_degree_le (x : σ.constraint_type_map_ring_hom_group → R) (c : σ.Γ) (s : σ.poly_degree_bound_structure) :
    poly_degree_le (σ.wt s * σ.degree_param_map_ring_hom_group ^ 2) (num_poly x c s) :=
  has_property_linear_recurrence_and_polynomial_bounds_2 _

theorem poly_c_map_ring_hom (f : R →+* S) (x : σ.constraint_type_map_ring_hom_group → R) (c : σ.Γ) :
    eqn_poly (fun l => f (x l)) c = (eqn_poly x c).map (mapRingHom f) :=
  monic_polynomial_map_ring_hom f _

theorem poly_cs_map_ring_hom (f : R →+* S) (x : σ.constraint_type_map_ring_hom_group → R) (c : σ.Γ) (s : σ.poly_degree_bound_structure) :
    num_poly (fun l => f (x l)) c s = (num_poly x c s).map (mapRingHom f) :=
  coeff_map_ring_hom_linear_recurrence_and_polynomial_bounds f _

theorem map_ring_hom_map_ring_hom_group_2 (f : R →+* S) (N : σ.poly_degree_bound_structure → R[X][Y]) (c : σ.Γ) (d : ℕ) (q : R[X][Y]) :
    σ.transition_poly (fun s => (N s).map (mapRingHom f)) c d (q.map (mapRingHom f)) =
      (σ.transition_poly N c d q).map (mapRingHom f) :=
  aeval_triple_commutes_map f d q _ _ _

theorem map_ring_hom_map_ring_hom_group_3 (f : R →+* S) (G : σ.Γ → R[X][Y]) (N : σ.poly_degree_bound_structure → R[X][Y]) (c : σ.Γ) :
    σ.aux_poly (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c =
      (σ.aux_poly G N c).map (mapRingHom f) := by
  rw [aux_poly, aux_poly, derivative_map, map_ring_hom_map_ring_hom_group_2]

theorem map_ring_hom_map_ring_hom_group_4 (f : R →+* S) (G : σ.Γ → R[X][Y]) (N : σ.poly_degree_bound_structure → R[X][Y]) (c : σ.Γ) :
    σ.cover_poly (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c =
      (σ.cover_poly G N c).map (mapRingHom f) :=
  map_commute_linear_recurrence_and_polynomial_bounds_3 f _ _ _

theorem poly_c_is_poly_family (j : σ.constraint_type_map_ring_hom_group → ι) (c : σ.Γ) : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun _ _ x => eqn_poly (fun l => x (j l)) c :=
  fun _ _ _ _ f x => poly_c_map_ring_hom f (fun l => x (j l)) c

theorem poly_cs_is_poly_family (j : σ.constraint_type_map_ring_hom_group → ι) (c : σ.Γ) (s : σ.poly_degree_bound_structure) :
    commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun _ _ x => num_poly (fun l => x (j l)) c s :=
  fun _ _ _ _ f x => poly_cs_map_ring_hom f (fun l => x (j l)) c s

theorem preserves_poly_family_map_ring_hom_group_2 {E : family_of_polynomials ι} {N : σ.poly_degree_bound_structure → family_of_polynomials ι} (hN : ∀ s, commutes_with_ring_map_linear_recurrence_and_polynomial_bounds (N s))
    (hE : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E) (c : σ.Γ) (d : ℕ) : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun R _ x => σ.transition_poly (fun s => N s R x) c d (E R x) :=
  commutes_with_ring_map_linear_recurrence_and_polynomial_bounds.poly_homogeneous_eval hE (hN _) (hN _) (hN _) d

theorem preserves_poly_family_map_ring_hom_group_3 {G : σ.Γ → family_of_polynomials ι} {N : σ.poly_degree_bound_structure → family_of_polynomials ι} (hG : ∀ c, commutes_with_ring_map_linear_recurrence_and_polynomial_bounds (G c))
    (hN : ∀ s, commutes_with_ring_map_linear_recurrence_and_polynomial_bounds (N s)) (c : σ.Γ) :
    commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun R _ x => σ.aux_poly (fun c => G c R x) (fun s => N s R x) c :=
  preserves_poly_family_map_ring_hom_group_2 hN (hG c).bounded_poly_derivative c _

theorem preserves_poly_family_map_ring_hom_group_4 {G : σ.Γ → family_of_polynomials ι} {N : σ.poly_degree_bound_structure → family_of_polynomials ι} (hG : ∀ c, commutes_with_ring_map_linear_recurrence_and_polynomial_bounds (G c))
    (hN : ∀ s, commutes_with_ring_map_linear_recurrence_and_polynomial_bounds (N s)) (c : σ.Γ) :
    commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun R _ x => σ.cover_poly (fun c => G c R x) (fun s => N s R x) c :=
  (hG _).ternary_op (hN _) (hN _)

theorem core_is_poly_family (j : σ.constraint_type_map_ring_hom_group → ι) : ring_like_structure_on_relation fun _ _ x => Core fun l => x (j l) := by
  have hG : ∀ c, commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun _ _ x => eqn_poly (fun l => x (j l)) c := poly_c_is_poly_family j
  have hN : ∀ s, commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun _ _ x => num_poly_base (fun l => x (j l)) s := fun s => poly_cs_is_poly_family j _ s
  have hm : ∀ c (R : Type) [CommRing R] (x : ι → R), (eqn_poly (fun l => x (j l)) c).Monic :=
    fun c _ _ _ => poly_c_is_monic _ c
  have every_mv_polynomial_is_bounded := preserves_poly_family_map_ring_hom_group_3 hG hN
  have hwr := preserves_poly_family_map_ring_hom_group_4 hG hN
  have irred := ring_like_structure_on_relation.forall' fun c => ring_like_structure_on_relation.approximation_parametrized_family (fun a q => j (.irred c a q)) fun a =>
    ((hG c).ternary_op (hG c).bounded_poly_derivative (commutes_with_ring_map_linear_recurrence_and_polynomial_bounds.specific_monomial_is_polynomial _ a)).modby_mono (hG c) (hm c)
  have unit := ring_like_structure_on_relation.forall' fun c => ring_like_structure_on_relation.monic_divisibility_by_family (hG c)
    (((poly_cs_is_poly_family j c (σ.s c 0)).mul (commutes_with_ring_map_linear_recurrence_and_polynomial_bounds.sum_monomial_from_coefficients fun q => j (.unit c q))).sub_2
      ((hG c).bounded_poly_derivative.pow (4 * σ.degree_param_map_ring_hom_group + 1))) (hm c)
  have nonzero := ring_like_structure_on_relation.forall' fun c => ring_like_structure_on_relation.approximation_parametrized_family (α := Unit) (fun _ q => j (.nonzero c q)) fun _ =>
    ((hN (σ.s c 0)).mul (every_mv_polynomial_is_bounded c)).modby_mono (hG σ.base_point_of_sigma) (hm σ.base_point_of_sigma)
  have mapped_w_divisibility := ring_like_structure_on_relation.monic_divisibility_by_family (hG σ.base_point_of_sigma)
    ((hN (σ.s σ.base_point_of_sigma 1)).sub_2 (commutes_with_ring_map_linear_recurrence_and_polynomial_bounds.indeterminate_X_commutes_with_ring_map.mul (hN (σ.s σ.base_point_of_sigma 0)))) (hm σ.base_point_of_sigma)
  have scale_by_five_modulus := ring_like_structure_on_relation.monic_divisibility_by_family (hG σ.base_point_of_sigma)
    ((hN (σ.s σ.base_point_of_sigma 2)).sub_2 (commutes_with_ring_map_linear_recurrence_and_polynomial_bounds.var_Y.mul (hN (σ.s σ.base_point_of_sigma 0)))) (hm σ.base_point_of_sigma)
  have eqn := ring_like_structure_on_relation.forall' fun c =>
    ring_like_structure_on_relation.monic_divisibility_by_family (hG σ.base_point_of_sigma) (preserves_poly_family_map_ring_hom_group_2 hN (hG c) c σ.degree_param_map_ring_hom_group) (hm σ.base_point_of_sigma)
  have transition := ring_like_structure_on_relation.forall' fun c => ring_like_structure_on_relation.forall' fun s => ring_like_structure_on_relation.monic_divisibility_by_family (hG σ.base_point_of_sigma)
    (((hN s).mul ((((hN (σ.s c 0)).pow (σ.degree_param_map_ring_hom_group + 2)).mul ((every_mv_polynomial_is_bounded c).pow σ.degree_param_map_ring_hom_group)).pow (σ.wt s))).sub_2
      ((preserves_poly_family_map_ring_hom_group_2 hN (poly_cs_is_poly_family j c s) c (σ.wt s * σ.degree_param_map_ring_hom_group ^ 2)).mul
        (((hwr c).mul ((hG σ.base_point_of_sigma).bounded_poly_derivative.pow (σ.degree_param_map_ring_hom_group - 1))).pow (σ.wt s))))
    (hm σ.base_point_of_sigma)
  have cover := ring_like_structure_on_relation.forall' fun b => ring_like_structure_on_relation.forall' fun i => ring_like_structure_on_relation.monic_divisibility_by_family (hG σ.base_point_of_sigma)
    (((hN (σ.s (σ.base b) i)).pow (4 * σ.degree_param_map_ring_hom_group + 1)).sub_2 (commutes_with_ring_map_linear_recurrence_and_polynomial_bounds.finsum_x Finset.univ fun b' _ =>
      (preserves_poly_family_map_ring_hom_group_2 hN (commutes_with_ring_map_linear_recurrence_and_polynomial_bounds.sum_monomial_from_coefficients fun q => j (.cover b i b' q)) (σ.base b')
        (3 * σ.degree_param_map_ring_hom_group + 1)).mul ((hN (σ.s (σ.base b') 0)).mul (every_mv_polynomial_is_bounded (σ.base b')))))
    (hm σ.base_point_of_sigma)
  have inf := ring_like_structure_on_relation.monic_divisibility_by_family (hG σ.base_point_of_sigma) (((hN (σ.s (σ.base 1) 0)).pow 19).sub_2
    (((hN (σ.inf 0)).mul ((hN (σ.s σ.base_point_of_sigma 0)).pow 9)).add
      ((hN (σ.inf 1)).mul (((hN (σ.s σ.base_point_of_sigma 0)).pow 8).mul
        ((hG σ.base_point_of_sigma).bounded_poly_derivative.pow (4 * σ.degree_param_map_ring_hom_group)))))) (hm σ.base_point_of_sigma)
  refine (irred.ramsey_and (unit.ramsey_and (nonzero.ramsey_and (mapped_w_divisibility.ramsey_and (scale_by_five_modulus.ramsey_and (eqn.ramsey_and (transition.ramsey_and
    (cover.ramsey_and inf)))))))).congr fun R _ x => ?_
  exact ⟨fun ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero⟩ => ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero⟩,
    fun ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero⟩ => ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero⟩⟩

theorem is_poly_family {α : Type} [DecidableEq α] {d : ℕ} (f : α → σ.poly_degree_bound_structure) (j : σ.constraint_type_map_ring_hom_group → ι)
    (l : α → bounded_degree_index d → ι) : ring_like_structure_on_relation fun _ _ x => modular_pairing_condition (fun v => x (j v)) f fun a q => x (l a q) :=
  ring_like_structure_on_relation.approximation_parametrized_family l fun a =>
    (poly_cs_is_poly_family j _ (f a)).modby_mono (poly_c_is_poly_family j _) fun _ _ _ => poly_c_is_monic _ _

theorem Core.map {x : σ.constraint_type_map_ring_hom_group → R} (h : Core x) (f : R →+* S) : Core fun l => f (x l) :=
  (core_is_poly_family (ι := σ.constraint_type_map_ring_hom_group) id).map f h

theorem modular_pairing_condition.map {α : Type} [DecidableEq α] {d : ℕ} {x : σ.constraint_type_map_ring_hom_group → R} {e : α → σ.poly_degree_bound_structure}
    {L : α → bounded_degree_index d → R} (h : modular_pairing_condition x e L) (f : R →+* S) :
    modular_pairing_condition (fun l => f (x l)) e fun a q => f (L a q) :=
  (is_poly_family (ι := σ.constraint_type_map_ring_hom_group ⊕ α × bounded_degree_index d) e Sum.inl fun a q => Sum.inr (a, q)).map f
    (x := Sum.elim x fun p => L p.1 p.2) h

end hyperbolic_graph_data

namespace tower_data_linear_recurrence_and_polynomial_bounds

variable {β : tower_data_linear_recurrence_and_polynomial_bounds σ}

private theorem monomial_sum_degree_lt (y : β.tower_index → R) :
    (∑ j : Fin β.d, monomial j.val (y (.coeff j))).degree < β.d := by
  simp only [← C_mul_X_pow_eq_monomial]
  exact degree_sum_fin_lt _

theorem monic_tree_polynomial_construction (y : β.tower_index → R) : (tower_polynomial_pi y).Monic := by
  nontriviality R
  refine (monic_X_pow β.d).add_of_left ?_
  rw [degree_X_pow]
  exact monomial_sum_degree_lt y

theorem nat_degree_eq [Nontrivial R] (y : β.tower_index → R) : (tower_polynomial_pi y).natDegree = β.d := by
  rw [tower_polynomial_pi, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact monomial_sum_degree_lt y

theorem map_tree_polynomial_construction_2 (f : R →+* S) (y : β.tower_index → R) :
    tower_polynomial_pi (fun l => f (y l)) = (tower_polynomial_pi y).map f := by
  simp only [tower_polynomial_pi, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum, map_monomial]

theorem compose_eval_tree_polynomial_construction (j : β.tower_index → ι) : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun _ _ x => C (tower_polynomial_pi fun l => x (j l)) := by
  intro R S _ _ f x
  dsimp only
  rw [Polynomial.map_C, coe_mapRingHom, map_tree_polynomial_construction_2]

private theorem sub_constant (j : β.tower_index → ι) (i : Fin β.r) :
    commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun _ _ x => C (tower_polynomial_pi (fun l => x (j l)) - C (tower_value_map (fun l => x (j l)) i)) := by
  intro R S _ _ f x
  dsimp only
  rw [Polynomial.map_C, coe_mapRingHom, Polynomial.map_sub, map_tree_polynomial_construction_2, Polynomial.map_C]
  rfl

private theorem derivative_tree_polynomial_construction (j : β.tower_index → ι) :
    commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun _ _ x => C (derivative (tower_polynomial_pi fun l => x (j l))) := by
  intro R S _ _ f x
  dsimp only
  rw [Polynomial.map_C, coe_mapRingHom, map_tree_polynomial_construction_2, derivative_map]

theorem compose_tree_polynomial_construction (j : σ.constraint_type_map_ring_hom_group → ι) (j' : β.tower_index → ι) :
    ring_like_structure_on_relation fun _ _ x => tower_solution (fun l => x (j' l)) fun l => x (j l) := by
  have hG := hyperbolic_graph_data.poly_c_is_poly_family j σ.base_point_of_sigma
  have hN : ∀ s, commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun _ _ x => hyperbolic_graph_data.num_poly_base (fun l => x (j l)) s := fun s => hyperbolic_graph_data.poly_cs_is_poly_family j _ s
  have hm : ∀ (R : Type) [CommRing R] (x : ι → R), (hyperbolic_graph_data.eqn_poly_base fun l => x (j l)).Monic :=
    fun _ _ _ => hyperbolic_graph_data.poly_c_is_monic _ _
  have eta := ring_like_structure_on_relation.monic_divisibility_by_family hG (((commutes_with_ring_map_linear_recurrence_and_polynomial_bounds.finset_prod_x Finset.univ fun i _ => sub_constant j' i).mul
    ((hN (σ.s σ.base_point_of_sigma 0)).pow β.m)).sub_2
    ((hN β.eta).mul ((derivative_tree_polynomial_construction j').mul (hG.bounded_poly_derivative.pow σ.degree_param_map_ring_hom_group)))) hm
  have factor := ring_like_structure_on_relation.forall' fun i => ring_like_structure_on_relation.forall' fun e => ring_like_structure_on_relation.monic_divisibility_by_family hG
    (((sub_constant j' i).mul (hN (β.bot i e))).sub_2 ((hN (β.top i e)).mul ((hN β.eta).pow (e.val + 1)))) hm
  have bezout_identity_for_norm_derivative := ring_like_structure_on_relation.forall' fun i => ring_like_structure_on_relation.monic_divisibility_by_family hG (((hN (σ.s σ.base_point_of_sigma 0)).pow β.M).sub_2
    (((sub_constant j' i).mul (hN (β.poly_degree_bound_3 i))).add (commutes_with_ring_map_linear_recurrence_and_polynomial_bounds.finsum_x Finset.univ fun e _ =>
      (hN (β.poly_degree_bound_2 i e)).mul ((hN (β.top i e)).mul (hN (β.bot i e)))))) hm
  have inverse : ring_like_structure_on_relation fun _ _ x => ∀ a b : Fin β.r, a ≠ b →
      (tower_value_map (fun l => x (j' l)) a - tower_value_map (fun l => x (j' l)) b) * x (j' (.inverse a b)) = 1 := by
    refine ring_like_structure_on_relation.forall' fun a => ring_like_structure_on_relation.forall' fun b => ?_
    by_cases hab : a = b
    · exact (ring_like_structure_on_relation.aeval_in_filtered_ring_exact_weight 0 0).congr fun _ _ _ => by simp [hab]
    · refine (ring_like_structure_on_relation.aeval_in_filtered_ring_exact_weight ((MvPolynomial.X (j' (.value a)) - MvPolynomial.X (j' (.value b))) *
        MvPolynomial.X (j' (.inverse a b))) 1).congr fun _ _ _ => ?_
      simp [hab, tower_value_map]
  refine (eta.ramsey_and (factor.ramsey_and (bezout_identity_for_norm_derivative.ramsey_and inverse))).congr fun R _ x => ?_
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

theorem tower_solution.map {x : σ.constraint_type_map_ring_hom_group → R} {y : β.tower_index → R} (h : tower_solution y x) (f : R →+* S) :
    tower_solution (fun l => f (y l)) fun l => f (x l) :=
  (compose_tree_polynomial_construction (ι := σ.constraint_type_map_ring_hom_group ⊕ β.tower_index) Sum.inl Sum.inr).map f (x := Sum.elim x y) h

end tower_data_linear_recurrence_and_polynomial_bounds

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
