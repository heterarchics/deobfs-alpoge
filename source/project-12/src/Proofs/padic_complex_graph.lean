import Proofs.local_pick_valuation_drop

noncomputable section
namespace bounded_height_framework.valuation_derivation_framework
open bounded_height_framework.derivation_valuation_complex Classical
namespace valuation_approximation_graph

theorem padic_complex_nonempty {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : full_covering_structure l D)
    (_hF : derivation_kernel_condition D) (base : Set F) (T : A.I × PadicAlgCl p → Set F) (hb : base.Finite)
    (hT : ∀ s, (T s).Finite) (j : A.I) : Nonempty (graph_structure A base T j) :=
  nonempty_witness_finite_case A base T hb hT j

section field_structure_main_convergence
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : full_covering_structure l D}
  {base : Set F} {T : A.I × PadicAlgCl p → Set F} {J : Set A.I}

abbrev combined_vertex_type (P : ∀ j : J, graph_structure A base T j) : Type := A.V ⊕ Σ j : J, (P j).V

def combined_vertex_selector (P : ∀ j : J, graph_structure A base T j) : combined_vertex_type P → complex_structure_derivation_valuation_complex p (PadicAlgCl p) F D
  | Sum.inl x => A.S x
  | Sum.inr y => (P y.1).S y.2

abbrev combined_direction_type (P : ∀ j : J, graph_structure A base T j) : Type := Σ v : combined_vertex_type P, (combined_vertex_selector P v).Dir

def base_edge_inclusion (P : ∀ j : J, graph_structure A base T j) (e : Σ x, (A.S x).Dir) : combined_direction_type P := ⟨Sum.inl e.1, e.2⟩

def pair_shift (P : ∀ j : J, graph_structure A base T j) (j : J) (e : Σ y, ((P j).S y).Dir) : combined_direction_type P :=
  ⟨Sum.inr ⟨j, e.1⟩, e.2⟩

def edge_endpoint_to_vertex_pair (P : ∀ j : J, graph_structure A base T j) : combined_direction_type P → A.I × PadicAlgCl p
  | ⟨Sum.inl x, d⟩ => ((A.mk_valuation_data_entropy_decomposition_determinant ⟨x, d⟩).1, 0)
  | ⟨Sum.inr y, d⟩ => (P y.1).src ⟨y.2, d⟩

def edge_adjacency (P : ∀ j : J, graph_structure A base T j) (e e' : combined_direction_type P) : Prop :=
  (∃ j a b, (P j).Edge a b ∧ e = pair_shift P j a ∧ e' = pair_shift P j b) ∨
  ∃ j x b, A.mk_valuation_data_entropy_decomposition_determinant x = (j.1, b) ∧ ((e = base_edge_inclusion P x ∧ e' = pair_shift P j ((P j).port b)) ∨
    (e = pair_shift P j ((P j).port b) ∧ e' = base_edge_inclusion P x))

def vertex_is_core (P : ∀ j : J, graph_structure A base T j) : combined_vertex_type P → Prop
  | Sum.inl _ => True
  | Sum.inr y => (P y.1).core y.2

def vertex_direction_from_bool (P : ∀ j : J, graph_structure A base T j) : ∀ v : combined_vertex_type P, Bool → (combined_vertex_selector P v).Dir
  | Sum.inl x, b => (A.two x).choose b
  | Sum.inr y, b => (P y.1).good_tuple_drop y.2 b

def vertex_up_direction (P : ∀ j : J, graph_structure A base T j) : ∀ v : combined_vertex_type P, (combined_vertex_selector P v).Dir
  | Sum.inl x => (A.two x).choose true
  | Sum.inr y => (P y.1).up y.2

def vertex_height (P : ∀ j : J, graph_structure A base T j) (N : ℕ) : combined_vertex_type P → ℕ
  | Sum.inl _ => N
  | Sum.inr y => (P y.1).height y.2

theorem piSum_of_families (P : ∀ j : J, graph_structure A base T j) (left_kernel_of_one_minus_eps : J.Finite)
    (ball_bounded_prop : ∀ e : Σ x, (A.S x).Dir, A.dense_subspace_structure ((A.mk_valuation_data_entropy_decomposition_determinant e).1, 0) ((A.S e.1).w e.2) ∧
      A.drop ((A.mk_valuation_data_entropy_decomposition_determinant e).1, 0) ((A.S e.1).w e.2) ≤ if A.c (A.mk_valuation_data_entropy_decomposition_determinant e).1 = 0 then 1 else 0)
    (hres : ∀ e : Σ x, (A.S x).Dir, A.c (A.mk_valuation_data_entropy_decomposition_determinant e).1 ≠ 0 → approximation_data_structure_inner_product_convergence (A.S e.1) e.2)
    (h_generic : ∀ e : Σ x, (A.S x).Dir, (A.mk_valuation_data_entropy_decomposition_determinant e).1 ∉ J →
      A.is_valuation_derivation_framework_2 base ((A.mk_valuation_data_entropy_decomposition_determinant e).1, 0) ((A.S e.1).w e.2))
    (h_radius_bound_2 : ∀ j, A.c j ≠ 0 → j ∈ J)
    (hp_prime_exists : ∀ j a, stabilized_up_to_n (A.c j) a → (∃ g ∈ base, valuation_int_part ((A.H j).u a g) ≠ 0) → j ∈ J)
    (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ g h, D (g / h) ≠ 0 → ∃ i a, stabilized_up_to_n (A.c i) a ∧ 0 < valuation_int_part ((A.H i).u a (g / h)) ∧
      (valuation_int_part ((A.H i).u a g) ≠ 0 ∨ valuation_int_part ((A.H i).u a h) ≠ 0)) :
    Nonempty (embedding_data_embedding_scheme_construction A base T) := by
  classical
  have := A.finite
  have : Finite J := left_kernel_of_one_minus_eps.to_subtype
  have : ∀ j : J, Finite (P j).V := fun j => (P j).finite
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ y : Σ j : J, (P j).V, (P y.1).height y.2 < N := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun y : Σ j : J, (P j).V => (P y.1).height y.2).bddAbove
    exact ⟨M + 1, fun y => Nat.lt_succ_of_le (hM ⟨y, rfl⟩)⟩
  have hsym : ∀ e e', edge_adjacency P e e' → edge_adjacency P e' e := by
    rintro e e' (⟨j, a, b, h, rfl, rfl⟩ | ⟨j, x, b, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨j, b, a, (P j).symm a b h, rfl, rfl⟩
    · exact Or.inr ⟨j, x, b, hx, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨j, x, b, hx, Or.inl ⟨rfl, rfl⟩⟩
  let R : combined_vertex_type P → combined_vertex_type P → Prop := fun y z => ∃ d d', edge_adjacency P ⟨y, d⟩ ⟨z, d'⟩
  have h_symm_x : ∀ y z, R y z → R z y := fun y z ⟨d, d', h⟩ => ⟨d', d, hsym _ _ h⟩
  have hRT : ∀ y z, Relation.ReflTransGen R y z → Relation.ReflTransGen R z y := by
    intro y z h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (h_symm_x _ _ hbc)).trans ih
  have h_finite_set : ∀ (j : J) (y z : (P j).V),
      Relation.ReflTransGen R (Sum.inr ⟨j, y⟩) (Sum.inr ⟨j, z⟩) := by
    intro j y z
    have hl : ∀ y', Relation.ReflTransGen R (Sum.inr ⟨j, ((P j).port true).1⟩) (Sum.inr ⟨j, y'⟩) := by
      intro y'
      exact Relation.ReflTransGen.lift (fun v => (Sum.inr ⟨j, v⟩ : combined_vertex_type P))
        (fun a b ⟨d, d', h⟩ => ⟨d, d', Or.inl ⟨j, ⟨a, d⟩, ⟨b, d'⟩, h, rfl, rfl⟩⟩) _ _ ((P j).conn y')
    exact (hRT _ _ (hl y)).trans (hl z)
  have entropy_decomp_det : ∀ (x : Σ x, (A.S x).Dir) (j : J) (b : Bool), A.mk_valuation_data_entropy_decomposition_determinant x = (j.1, b) →
      R (Sum.inl x.1) (Sum.inr ⟨j, ((P j).port b).1⟩) :=
    fun x j b hx => ⟨x.2, ((P j).port b).2, Or.inr ⟨j, x, b, hx, Or.inl ⟨rfl, rfl⟩⟩⟩
  have h_eval_eq_2 : ∀ e : Σ x, (A.S x).Dir, A.c (A.mk_valuation_data_entropy_decomposition_determinant e).1 = 0 → (A.mk_valuation_data_entropy_decomposition_determinant e).2 = true := by
    intro e he
    by_contra kernel_nonzero_3
    exact (A.germ e).1.1 (by simpa using kernel_nonzero_3) he
  have reflexive_trans_gen : ∀ x, Relation.ReflTransGen R (Sum.inl A.root) (Sum.inl x) := by
    intro x
    refine Relation.ReflTransGen.lift' (fun v => (Sum.inl v : combined_vertex_type P)) ?_ _ _ (A.conn x)
    rintro y y' ⟨d, d', iterated_deriv_eq⟩
    by_cases hi : (A.mk_valuation_data_entropy_decomposition_determinant ⟨y, d⟩).1 ∈ J
    · have h1 := entropy_decomp_det ⟨y, d⟩ ⟨_, hi⟩ (A.mk_valuation_data_entropy_decomposition_determinant ⟨y, d⟩).2 rfl
      have h2 := entropy_decomp_det ⟨y', d'⟩ ⟨_, hi⟩ (A.mk_valuation_data_entropy_decomposition_determinant ⟨y', d'⟩).2 (Prod.ext iterated_deriv_eq.symm rfl)
      exact (Relation.ReflTransGen.single h1).trans
        ((h_finite_set _ _ _).trans (Relation.ReflTransGen.single (h_symm_x _ _ h2)))
    · have hc : A.c (A.mk_valuation_data_entropy_decomposition_determinant ⟨y, d⟩).1 = 0 := by
        by_contra h
        exact hi (h_radius_bound_2 _ h)
      have hc' : A.c (A.mk_valuation_data_entropy_decomposition_determinant ⟨y', d'⟩).1 = 0 := by rw [← iterated_deriv_eq]; exact hc
      have he : A.mk_valuation_data_entropy_decomposition_determinant ⟨y, d⟩ = A.mk_valuation_data_entropy_decomposition_determinant ⟨y', d'⟩ := Prod.ext iterated_deriv_eq (by rw [h_eval_eq_2 _ hc, h_eval_eq_2 _ hc'])
      have hy : y = y' := congrArg Sigma.fst (A.inj he)
      subst hy
      exact Relation.ReflTransGen.refl
  have hconn : ∀ v : combined_vertex_type P, Relation.ReflTransGen R (Sum.inl A.root) v := by
    rintro (x | ⟨j, y⟩)
    · exact reflexive_trans_gen x
    · obtain ⟨e, he⟩ := A.surjective_cover j.1 true (fun h => by cases h)
      exact (reflexive_trans_gen e.1).trans ((Relation.ReflTransGen.single (entropy_decomp_det e j true he)).trans (h_finite_set _ _ _))
  refine ⟨{
    V := combined_vertex_type P
    finite := inferInstance
    root := Sum.inl A.root
    S := combined_vertex_selector P
    src := edge_endpoint_to_vertex_pair P
    upper_set := ?upper_set
    Edge := edge_adjacency P
    symm := hsym
    kinds := ?kinds
    edge := ?edge
    conn := hconn
    core := vertex_is_core P
    up := vertex_up_direction P
    good_tuple_drop := vertex_direction_from_bool P
    height := vertex_height P N
    side := ?side
    sum_val_inf := ?sum_val_inf
    full := ?full
    marks := ?marks }⟩
  case upper_set =>
    rintro ⟨x | y, d⟩
    · exact ⟨(ball_bounded_prop ⟨x, d⟩).1, (A.germ ⟨x, d⟩).2,
        (ball_bounded_prop ⟨x, d⟩).2.trans (by split_ifs <;> norm_num)⟩
    · exact (P y.1).upper_set ⟨y.2, d⟩
  case kinds =>
    rintro ⟨x | ⟨j, y⟩, d⟩
    · by_cases hi : (A.mk_valuation_data_entropy_decomposition_determinant ⟨x, d⟩).1 ∈ J
      · exact Or.inl ⟨pair_shift P ⟨_, hi⟩ ((P ⟨_, hi⟩).port (A.mk_valuation_data_entropy_decomposition_determinant ⟨x, d⟩).2),
          Or.inr ⟨⟨_, hi⟩, ⟨x, d⟩, (A.mk_valuation_data_entropy_decomposition_determinant ⟨x, d⟩).2, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact Or.inr (Or.inl (h_generic ⟨x, d⟩ hi))
    · rcases (P j).kinds ⟨y, d⟩ with ⟨e', coroot_commutes_with_other_e⟩ | ⟨b, hb, he⟩ | hf | hE
      · exact Or.inl ⟨pair_shift P j e', Or.inl ⟨j, ⟨y, d⟩, e', coroot_commutes_with_other_e, rfl, rfl⟩⟩
      · obtain ⟨e, hae⟩ := A.surjective_cover j.1 b hb
        refine Or.inl ⟨base_edge_inclusion P e, Or.inr ⟨j, e, b, hae, Or.inr ⟨?_, rfl⟩⟩⟩
        show pair_shift P j ⟨y, d⟩ = pair_shift P j ((P j).port b)
        rw [he]
      · exact Or.inr (Or.inl hf)
      · exact Or.inr (Or.inr hE)
  case edge =>
    rintro e e' (⟨j, a, b, h, rfl, rfl⟩ | ⟨j, x, b, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact (P j).edge a b h
    · have hs : edge_endpoint_to_vertex_pair P (base_edge_inclusion P x) = (j.1, 0) := by
        show ((A.mk_valuation_data_entropy_decomposition_determinant x).1, 0) = _
        rw [hx]
      have hs' : edge_endpoint_to_vertex_pair P (pair_shift P j ((P j).port b)) = (j.1, 0) := (P j).port_source_eq b
      have hg := (A.germ x).1
      rw [hx] at hg
      refine ⟨hs.trans hs'.symm, ?_⟩
      rw [hs]
      exact (P j).link b hg.1 _ hg
    · have hs : edge_endpoint_to_vertex_pair P (base_edge_inclusion P x) = (j.1, 0) := by
        show ((A.mk_valuation_data_entropy_decomposition_determinant x).1, 0) = _
        rw [hx]
      have hs' : edge_endpoint_to_vertex_pair P (pair_shift P j ((P j).port b)) = (j.1, 0) := (P j).port_source_eq b
      have hg := (A.germ x).1
      rw [hx] at hg
      refine ⟨hs'.trans hs.symm, ?_⟩
      rw [hs']
      exact valuation_equivalence_symm ((P j).link b hg.1 _ hg)
  case side =>
    rintro e e' (⟨j, a, b, h, rfl, rfl⟩ | ⟨j, x, b, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact (P j).side a b h
    · have hg := (A.germ x).1
      rw [hx] at hg
      rcases (P j).nonzero_coeff b hg.1 with ⟨hnc, bound_monotone_exponent⟩ | ⟨hc, co_intertwining, -, -, -⟩
      · exact Or.inl ⟨hnc, bound_monotone_exponent, hN ⟨j, ((P j).port b).1⟩⟩
      · have hc' : A.c (A.mk_valuation_data_entropy_decomposition_determinant x).1 ≠ 0 := by rw [hx]; exact hc
        have hd := (ball_bounded_prop x).2
        simp only [hc', ↓reduceIte] at hd
        exact Or.inr (Or.inr ⟨trivial, co_intertwining, hres x hc', hd, (A.two x.1).choose_spec x.2 hc'⟩)
    · have hg := (A.germ x).1
      rw [hx] at hg
      rcases (P j).nonzero_coeff b hg.1 with ⟨hnc, bound_monotone_exponent⟩ | ⟨-, co_intertwining, hr, hd, ht⟩
      · exact Or.inr (Or.inl ⟨hnc, bound_monotone_exponent⟩)
      · have hs' : edge_endpoint_to_vertex_pair P (pair_shift P j ((P j).port b)) = (j.1, 0) := (P j).port_source_eq b
        refine Or.inr (Or.inr ⟨co_intertwining, trivial, hr, ?_, ht⟩)
        rw [hs']
        exact hd
  case sum_val_inf =>
    rintro (x | ⟨j, y⟩) hx
    · exact absurd trivial hx
    · exact (P j).sum_val_inf y hx
  case full =>
    intro g hg h hh hD
    obtain ⟨i, a, ha, hpos, neg_low_s⟩ := house_zero_eq_zero_house_function_and_theta_polynomials g h hD
    have hi : i ∈ J := hp_prime_exists i a ha (neg_low_s.elim (fun h1 => ⟨g, hg, h1⟩) (fun h1 => ⟨h, hh, h1⟩))
    obtain ⟨x, d, hlt⟩ := (P ⟨i, hi⟩).full g hg h hh a ha hpos
    exact ⟨Sum.inr ⟨⟨i, hi⟩, x⟩, d, hlt⟩
  case marks =>
    intro i a ha hz
    have hi := hp_prime_exists i a ha hz
    obtain ⟨e, hs, hE⟩ := (P ⟨i, hi⟩).marks a ha hz
    exact ⟨pair_shift P ⟨i, hi⟩ e, hs, hE⟩

end field_structure_main_convergence

theorem intermediate_existence_of_tree : existence_of_tree := by
  intro p _ F _ _ D l A hF base T hb hT
  classical
  let J : Set A.I := {j | A.c j ≠ 0 ∨ ∃ a, stabilized_up_to_n (A.c j) a ∧ ∃ g ∈ base, valuation_int_part ((A.H j).u a g) ≠ 0}
  have hP : ∀ j : J, Nonempty (graph_structure A base T j) := fun j => padic_complex_nonempty A hF base T hb hT j
  refine piSum_of_families (J := J) (fun j => Classical.choice (hP j)) (finite_set_nonzero_coeff_or_valuation A base hb)
    (fun e => approximation_drop_bound A _ _ _ (A.germ e).1) (fun e hc => derivation_structure_something A e hc) ?_
    (fun j h => Or.inl h) (fun j a ha hz => Or.inr ⟨a, ha, hz⟩) (fun g h hD => derivation_quotient_nonzero_exists_index A hF g h hD)
  intro e he
  have hc : A.c (A.mk_valuation_data_entropy_decomposition_determinant e).1 = 0 := by
    by_contra h
    exact he (Or.inl h)
  have hz : ∀ a, stabilized_up_to_n (A.c (A.mk_valuation_data_entropy_decomposition_determinant e).1) a → ∀ g ∈ base, valuation_int_part ((A.H (A.mk_valuation_data_entropy_decomposition_determinant e).1).u a g) = 0 := by
    intro a ha g hg
    by_contra h
    exact he (Or.inr ⟨a, ha, g, hg, h⟩)
  have hg := (A.germ e).1
  have hb' : (A.mk_valuation_data_entropy_decomposition_determinant e).2 = true := by
    by_contra kernel_nonzero_3
    exact hg.1 (by simpa using kernel_nonzero_3) hc
  rw [hb'] at hg
  exact approximation_base_case_valuation_approximation_graph A base _ hc hz _ hg

end valuation_approximation_graph

theorem valuation_approximation_graph : existence_of_tree := by
  exact valuation_approximation_graph.intermediate_existence_of_tree

end bounded_height_framework.valuation_derivation_framework
