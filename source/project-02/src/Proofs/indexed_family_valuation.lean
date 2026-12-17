import Proofs.valuation_approximation_uniform

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

open Module
open scoped NNReal Classical

def uniformly_for_all_frames (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0), Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (t : Ω),
    transcendental_extension_setup L t → ∀ (X : Frame Ω F) (b : ring_hom_data L t), p L Ω F X b.1

structure galois_frame_structure.matroid_isomorphism {L : Type} [Field L] (S S' : galois_frame_structure L) where
  π : S.ι ≃ S'.ι
  φ : ∀ i, S.K i ≃ₐ[L] S'.K (π i)

def galois_frame_structure.matroid_isomorphism.single_element {L : Type} [Field L] {S S' : galois_frame_structure L} (I : S.matroid_isomorphism S') (β : S.dependent_pair_type) : S'.dependent_pair_type :=
  ⟨I.π β.1, β.2.map_3 ⟨(I.φ β.1).toRingEquiv, .refl L, (I.φ β.1).commutes⟩⟩

def galois_frame_structure.val {L : Type} [Field L] (S : galois_frame_structure L) (i : S.ι) : ℕ := (S.count_in_N.filter fun β => β.1 = i).card

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

namespace reduction_problem_data
variable {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) (b : Valuation Ω ℝ≥0)

def approx_condition_D (β : S.dependent_pair_type) (ξ : Ω) : Prop := b ξ < 1 ∧ (β ∈ S.count_in_N → M.v (S.H_dominates_image β).1 (M.par β) < b ξ)

def One (β : S.dependent_pair_type) (u : F) : Prop := (∀ x, M.Over x β → x.to_fin_conversion u = 0 ∧ b (x.val u - 1) < 1) ∧
  ∀ β' ∈ ({β, S.H_dominates_image β} : Set S.dependent_pair_type), M.v β'.1 u = 1 ∧ β'.2.upper_tail_sup 1 (M.red β'.1 u - 1)

def par_valuation_condition (β : S.dependent_pair_type) (c : Ω) (m : Valuation F ℝ≥0) : Prop :=
  valuation_subring_condition_Frame b m (M.par β / algebraMap Ω F c) ∧ ∀ a ∈ M.computable_with_exp_bound β, m a ≤ 1

def move {F' : Type} [Field F'] [Algebra Ω F'] (j : FieldIsomorphism Ω F' F) : reduction_problem_data Ω F' S where
  v i := (M.v i).comap j.σ.toRingHom
  red i f := M.red i (j.σ f)
  z i := j.σ.symm (M.z i)
  sp x := M.sp (x.map_3 j)
  par β := j.σ.symm (M.par β)

end reduction_problem_data

structure good_model (b : Valuation Ω ℝ≥0) {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) : Prop extends compatible_valuation_axioms b M.tovaluation_reduction_data_reduced_basis_valuation where
  slope : ∀ β a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.H_dominates_image β).1 (c' • a) = 1 →
    ∑ᶠ (x) (_ : M.Over x β), x.to_fin_conversion a = β.2.to_fin_conversion (M.red β.1 (c • a)) +
      if β ∈ S.count_in_N then (S.H_dominates_image β).2.to_fin_conversion (M.red (S.H_dominates_image β).1 (c' • a)) else 0
  par : ∀ β, M.par β ∈ M.computable_with_exp_bound β ∧ β.2.to_fin_conversion (M.red β.1 (M.par β)) = 1 ∧
    (β ∈ S.count_in_N → ∃ c, c ≠ 0 ∧ b c < 1 ∧ M.par β * M.par (S.H_dominates_image β) = algebraMap Ω F c)
  centre : ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → ∃ β, ∀ a ∈ M.computable_with_exp_bound β, w a ≤ 1

theorem full_reduction_structure_axioms.pre {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} (h : full_reduction_structure_axioms X b M) :
    good_model b M :=
  ⟨h.tocompatible_valuation_axioms, h.slope, h.par, h.centre⟩

def induction_scheme_reduced_basis_valuation (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0) (S : galois_frame_structure L), reduction_problem_data Ω F S → Prop) : Prop :=
  uniformly_for_all_frames fun L Ω F _ _ _ _ _ _ X b => ∀ (S : galois_frame_structure L) (M : reduction_problem_data Ω F S), good_model b M → p L Ω F X b S M

def skeleton_axioms : Prop := ∀ (L : Type) [Field L] (S : galois_frame_structure L),
  (∀ i, S.d i = 2 * genus_2 L (S.K i) - 2 + S.val i) ∧ (∀ i P, S.indicator_divisor i P = if ⟨i, P⟩ ∈ S.count_in_N then 1 else 0) ∧
  (∀ β, S.gen β ≠ 0 ∧ β.2.to_fin_conversion (S.gen β) = (S.X β.1).K β.2 + S.indicator_divisor β.1 β.2) ∧
  (∀ β ∈ S.count_in_N, S.val (S.H_dominates_image β).1 = 2 → S.tail_span β ∈ S.count_in_N ∧ S.tail_span β ≠ β ∧ S.tail_span (S.tail_span β) = β ∧
    ∀ γ ∈ S.count_in_N, γ.1 = (S.H_dominates_image β).1 ↔ γ = S.H_dominates_image β ∨ γ = S.H_dominates_image (S.tail_span β)) ∧
  (S.degree_parity_condition → ∀ β ∈ S.count_in_N, (β ∈ S.two_element_finset ↔ S.H_dominates_image β ∉ S.two_element_finset) ∧
    (β ∈ S.two_element_finset → S.val (S.H_dominates_image β).1 = 2 ∧ S.tail_span β ∈ S.two_element_finset)) ∧
  (∀ n E q, (∀ β ∈ S.count_in_N, E β.1 β.2 = 0) → (q ∈ S.poly_degree_bound_structure n E ↔
    (∀ i, q i ∈ (S.X i).R n (n • S.indicator_divisor i + E i)) ∧ ∀ β ∈ S.count_in_N,
      β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.H_dominates_image β).2.val (q (S.H_dominates_image β).1 * S.gen (S.H_dominates_image β) ^ n))) ∧
  ∀ (S' : galois_frame_structure L) (I : S.matroid_isomorphism S'), Function.Bijective I.single_element ∧ ((∀ β, I.single_element (S.H_dominates_image β) = S'.H_dominates_image (I.single_element β)) →
    (∀ β, I.single_element β ∈ S'.count_in_N ↔ β ∈ S.count_in_N) ∧ ∀ i, S'.d (I.π i) = S.d i ∧ S'.val (I.π i) = S.val i ∧
      genus_2 L (S'.K (I.π i)) = genus_2 L (S.K i))

def valuation_polynomial_identity : Prop := uniformly_for_all_frames fun _ Ω F _ _ _ _ _ _ _ b => ∀ (w : Valuation F ℝ≥0) (z : F), valuation_subring_condition_Frame b w z →
  ∀ (s : Finset ℤ) (c : ℤ → Ω), w (∑ k ∈ s, c k • z ^ k) = s.sup fun k => b (c k)

def derivative_condition : Prop := induction_scheme_reduced_basis_valuation fun L _ _ _ _ _ _ _ _ X b S M => ∀ i,
  (∀ f, M.v i f ≤ 1 → (∀ c, M.red i f ≠ algebraMap L (S.K i) c) →
    valuation_subring_condition_Frame b (M.v i) f ∧ M.v i (X.D f) = M.v i (X.D (M.z i))) ∧ valuation_subring_condition_Frame b (M.v i) (M.z i) ∧ X.D (M.z i) ≠ 0

def flat_data_structure : Prop := induction_scheme_reduced_basis_valuation fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β,
  (∀ x, M.Over x β → M.approx_condition_D b β (x.val (M.par β)) ∧ x.to_fin_conversion (M.par β - algebraMap Ω F (x.val (M.par β))) = 1) ∧
  (∀ ξ, M.approx_condition_D b β ξ → ∃! x, M.Over x β ∧ x.val (M.par β) = ξ) ∧ M.v β.1 (M.par β) = 1 ∧
  (β ∈ S.count_in_N → 0 < M.edge_length β ∧ M.edge_length (S.H_dominates_image β) = M.edge_length β)

def epi_spec_lifting_property : Prop := induction_scheme_reduced_basis_valuation fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β a, a ≠ 0 →
  ∃ (e : Ω) (k : ℤ) (m : Ω →₀ ℤ) (u : F), e ≠ 0 ∧ (β ∉ S.count_in_N → k = 0) ∧ (∀ ξ ∈ m.support, M.approx_condition_D b β ξ) ∧
    M.One b β u ∧ a = e • (M.par β ^ k * m.prod (fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) * u) ∧
      ∀ x, M.Over x β → x.to_fin_conversion a = m (x.val (M.par β))

def matrix_split_data : Prop := induction_scheme_reduced_basis_valuation fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β, (∃ A : Subring F, (A : Set F) = M.computable_with_exp_bound β) ∧
  ∀ a ∈ M.computable_with_exp_bound β, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ M.computable_with_exp_bound β, ∃ a'' ∈ M.computable_with_exp_bound β,
    a = algebraMap Ω F e + M.par β * a' + M.par (S.H_dominates_image β) * a''

def theta_map_rational_linear : Prop := induction_scheme_reduced_basis_valuation fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β (w : Valuation F ℝ≥0),
  (∀ c, w (algebraMap Ω F c) = b c) → (∀ a ∈ M.computable_with_exp_bound β, w a ≤ 1) →
    w = M.v β.1 ∨ w = M.v (S.H_dominates_image β).1 ∨ (w (M.par β) < 1 ∧ w (M.par (S.H_dominates_image β)) < 1)

def bounded_family_of_sections : Prop := induction_scheme_reduced_basis_valuation fun _ _ _ _ _ _ _ _ _ _ b _ M => ∀ β c, c ≠ 0 → M.approx_condition_D b β c →
  ∃ m, M.par_valuation_condition b β c m ∧ ∀ c' m', b c' = b c → M.par_valuation_condition b β c' m' → m' = m

def slope_bound_condition : Prop := induction_scheme_reduced_basis_valuation fun _ _ _ _ _ _ _ _ _ _ b S M => ∀ β ∈ S.count_in_N, ∀ a, (∀ x, M.Over x β → x.upper_tail_sup 0 a) →
  M.v β.1 a = 1 → neg_log (M.v (S.H_dominates_image β).1 a) ≤ β.2.to_fin_conversion (M.red β.1 a) * M.edge_length β ∧
    ∀ c m, M.approx_condition_D b β c → M.par_valuation_condition b β c m → neg_log (m a) ≤ β.2.to_fin_conversion (M.red β.1 a) * neg_log (b c)

def entropy_structure : Prop := induction_scheme_reduced_basis_valuation fun _ Ω F _ _ _ _ _ _ _ _ S _ => ∑ i, S.d i = 2 * genus_2 Ω F - 2

def fill_condition : Prop := induction_scheme_reduced_basis_valuation fun _ _ _ _ _ _ _ _ _ X b _ M => full_reduction_structure_axioms X b M

def phase_map_structure_matrix_quadratic_forms_3 : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ _ b _ M => ∀ (F' : Type) [Field F'] [Algebra Ω F'] [alg_closed_char_zero_with_transcendental_ext Ω F']
  (j : FieldIsomorphism Ω F' F), (∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c) → good_model (b.comap j.τ.toRingHom) (M.move j)

def action_condition_reduced_basis_valuation : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (S' : galois_frame_structure L) (M' : reduction_problem_data Ω F S'), good_model b M' →
  ∀ (j : FieldIsomorphism Ω F F), (∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c) → (∀ c, b (j.τ c) = b c) →
  ∀ π : S.ι ≃ S'.ι, (∀ i f, M'.v (π i) (j.σ f) = M.v i f) → ∃ I : S.matroid_isomorphism S', I.π = π ∧
    (∀ i f, M.v i f ≤ 1 → M'.red (I.π i) (j.σ f) = I.φ i (M.red i f)) ∧ (∀ β, I.single_element (S.H_dominates_image β) = S'.H_dominates_image (I.single_element β)) ∧
    (∀ x β, M'.Over (x.map_3 j) (I.single_element β) ↔ M.Over x β) ∧ (∀ β, M'.edge_length (I.single_element β) = M.edge_length β) ∧
    Function.Bijective I.single_element ∧
    ∀ β f, M.v β.1 f ≤ 1 → (I.single_element β).2.to_fin_conversion (M'.red (I.single_element β).1 (j.σ f)) = β.2.to_fin_conversion (M.red β.1 f)

def condition_reduced_basis_valuation_2 : Prop := induction_scheme_reduced_basis_valuation fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β ∈ S.count_in_N, M.gen X (S.H_dominates_image β) = -M.gen X β ∧
  β.2.upper_tail_sup 1 (M.scaled_reduction X (-1) (M.gen X β) β.1 / S.gen β - 1)

def surjective_pair_condition : Prop := frame_valuation_uniform_property fun _ _ _ _ _ _ _ _ _ X b S M => S.degree_parity_condition → ∀ n ≥ (2 : ℤ), ∀ y ∈ S.poly_degree_bound_structure n 0,
  ∃ q ∈ X.R n 0, frame_sup_norm_reduced_basis_valuation X n b q ≤ 1 ∧ M.scaled_reduction X n q = y

def bracketing_condition : Prop := frame_valuation_uniform_property fun L _ _ _ _ _ _ _ _ X b S M => S.degree_parity_condition → ∀ β ∈ S.two_element_finset, 0 < M.chain_property β ∧
  ∀ n ≥ (1 : ℤ), ∀ q ∈ X.R n 0, M.minimal_bound_implies_main X n β.1 q = 1 →
    (∀ P : valuation_subring_data_reduced_basis_valuation L (S.K β.1), ⟨β.1, P⟩ ∉ S.count_in_N → P.upper_tail_sup (-(n * (S.X β.1).K P)) (M.scaled_reduction X n q β.1)) ∧
    neg_log (M.minimal_bound_implies_main X n (S.tail_span β).1 q) ≤ β.2.to_fin_conversion (M.scaled_reduction X n q β.1 * S.gen β ^ n) * M.chain_property β ∧
    neg_log (frame_sup_norm_reduced_basis_valuation X n b q) ≤ β.2.to_fin_conversion (M.scaled_reduction X n q β.1 * S.gen β ^ n) * M.chain_property β

structure main_structure_reduced_basis_valuation : Prop where
  skel : skeleton_axioms
  gaussSum : valuation_polynomial_identity
  vertex : derivative_condition
  coord : flat_data_structure
  factor : epi_spec_lifting_property
  split : matrix_split_data
  inside : theta_map_rational_linear
  middle : bounded_family_of_sections
  slope_bound_cond : slope_bound_condition
  degree : entropy_structure
  fill : fill_condition
  move : phase_map_structure_matrix_quadratic_forms_3
  action : action_condition_reduced_basis_valuation
  cond_reduced_basis_2 : condition_reduced_basis_valuation_2
  surjective_cover : surjective_pair_condition
  chains : bracketing_condition

end bounded_height_framework.reduced_basis_valuation
