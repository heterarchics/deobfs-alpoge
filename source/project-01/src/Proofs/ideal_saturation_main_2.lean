import Proofs.wronskian_analytic_ideal

noncomputable section

open MvPolynomial Topology derivation_frame_existence
open Filter hiding map

namespace ideal_saturation_main_theorems

abbrev exponential_map_posdef (N : ℕ) (A : Type) [CommRing A] : Type := MvPolynomial (Fin N) A

abbrev atom_collection (N n a : ℕ) (A : Type) [CommRing A] : Type := Fin N → (Fin a → Fin (n + 1) → Fin N) → exponential_map_posdef N A

section Defs
variable {N n a : ℕ} {A J : Type} [CommRing A]

def saturation_2 (I : Ideal (exponential_map_posdef N A)) : Ideal (exponential_map_posdef N A) where
  carrier := {f | truncation_cone_approximation I f}
  add_mem' := fun {f g} hf hg l => by
    obtain ⟨u, hu⟩ := hf l
    obtain ⟨v, ratio_le_sum_cross⟩ := hg l
    refine ⟨u + v, ?_⟩
    rw [show X l ^ (u + v) * (f + g) = X l ^ v * (X l ^ u * f) + X l ^ u * (X l ^ v * g) by ring]
    exact I.add_mem (I.mul_mem_left _ hu) (I.mul_mem_left _ ratio_le_sum_cross)
  zero_mem' := fun _ => ⟨0, by simp⟩
  smul_mem' := fun c f hf l => by
    obtain ⟨u, hu⟩ := hf l
    refine ⟨u, ?_⟩
    rw [show X l ^ u * c • f = c * (X l ^ u * f) by rw [smul_eq_mul]; ring]
    exact I.mul_mem_left _ hu

def gen (G : J → exponential_map_posdef N A) : Ideal (exponential_map_posdef N A) := Ideal.span (Set.range G)

def span_2 {B : Type} [CommRing B] (φ : A →+* B) (G : J → exponential_map_posdef N A) : J → exponential_map_posdef N B := fun j => map φ (G j)

def is_pull_family (I : Ideal (exponential_map_posdef N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k) : Prop :=
  x ≠ 0 ∧ ∀ f ∈ I, eval₂ φ x f = 0

def matrix_submodule_retraction (I : Ideal (exponential_map_posdef N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k) (w : Fin (n + 1) → Fin N → k) :
    Prop := LinearIndependent k w ∧ (Submodule.span k (Set.range w) : Set (Fin N → k)) = base_to_add_hom I φ x

def Val (e : ℕ) (γ : atom_collection N n a A) {k : Type} [CommRing k] (φ : A →+* k) (x : Fin N → k) (w : Fin (n + 1) → Fin N → k)
    (c : k) : Prop := ∀ l S, eval₂ φ x (γ l S) = c * x l ^ e * ∏ t, (Matrix.of fun i j => w i (S t j)).det

def frobenius_energy_measure (c : ℕ) (G : J → exponential_map_posdef N A) : Prop := ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), is_pull_family (gen G) φ x →
  ∃ (ι : Fin c → J) (κ : Fin c → Fin N), eval₂ φ x (det_update_col_def G ι κ) ≠ 0

def strong_effective_nullstellensatz_c (c : ℕ) (G : J → exponential_map_posdef N A) : Prop := ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k),
  is_pull_family (gen G) φ x → ∃ (ι : Fin c → J) (κ : Fin c → Fin N) (h : exponential_map_posdef N A), (∀ j, h * G j ∈ gen (G ∘ ι)) ∧
    eval₂ φ x (h * det_update_col_def G ι κ) ≠ 0

def has_rational_expansion (I : Ideal (exponential_map_posdef N A)) : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : A →+* k) (l : Fin N → k),
  (∀ x, is_pull_family I φ x → ∑ i, l i * x i = 0) → l = 0

def homogeneous_effective_property (n d a b : ℕ) (G : J → exponential_map_posdef N A) : Prop := (∀ j, (G j).IsHomogeneous d) ∧ strong_effective_nullstellensatz_c (N - (n + 1)) G ∧
  ∃ e γ, exists_good_kahler_form n a b e (gen G) γ

def full_structural_property (n d a b : ℕ) (G : J → exponential_map_posdef N A) : Prop := homogeneous_effective_property n d a b G ∧ has_rational_expansion (gen G) ∧ linear_generation_condition (saturation_2 (gen G)) ∧
  ∀ f ∈ saturation_2 (gen G), f.IsHomogeneous d → f ∈ Submodule.span A (Set.range G)

def extended_jacobian_entry {c : ℕ} (G : Fin c → exponential_map_posdef N A) (κ : Fin c → Fin N) (j : Fin N) (f : exponential_map_posdef N A) : exponential_map_posdef N A :=
  det_update_col_def (Fin.cons f G : Fin (c + 1) → exponential_map_posdef N A) id (Fin.cons j κ)

def rel {c : ℕ} (e : ℕ) (γ : atom_collection N n a A) (G : Fin c → exponential_map_posdef N A) (κ : Fin c → Fin N) (μ : Fin (n + 1) → Fin N)
    (l l' : Fin N) (S S' : Fin a → Fin (n + 1) → Fin N) : exponential_map_posdef N A :=
  X l' ^ e * (∏ t, (Matrix.of fun i j => extended_jacobian_entry G κ (μ i) (X (S' t j))).det) * γ l S -
    X l ^ e * (∏ t, (Matrix.of fun i j => extended_jacobian_entry G κ (μ i) (X (S t j))).det) * γ l' S'

def schanuel_constants (G ξ : J → exponential_map_posdef N A) : Prop := ∃ (e : ℕ) (g : Fin N → Fin N → exponential_map_posdef N A), (∀ i l, (g i l).IsHomogeneous (e + 1)) ∧
  (∀ i l l', truncation_cone_approximation (gen G) (X l' ^ e * g i l - X l ^ e * g i l')) ∧
    ∀ j l, truncation_cone_approximation (gen G) (∑ i, pderiv i (G j) * g i l - X l ^ e * ξ j)

def local_holds_globally (A : Type) [CommRing A] (P : ∀ (L : Type) [Field L], (A →+* L) → Prop) : Prop :=
  ∃ u : A, u ≠ 0 ∧ ∀ (L : Type) [Field L] (φ : A →+* L), φ u ≠ 0 → P L φ

def homogeneous_component_dim {L : Type} [Field L] (I : Ideal (exponential_map_posdef N L)) (k : ℕ) : ℕ :=
  Module.finrank L ↥(I.restrictScalars L ⊓ homogeneousSubmodule (Fin N) L k)

end Defs

def saturation_axioms : Prop := ∀ (N : ℕ) (A : Type) [CommRing A] (I : Ideal (exponential_map_posdef N A)), I ≤ saturation_2 I ∧ saturation_2 (saturation_2 I) = saturation_2 I ∧
  (∀ I', I ≤ I' → saturation_2 I ≤ saturation_2 I') ∧
  (∀ (k : Type) [Field k] (φ : A →+* k) x, (is_pull_family (saturation_2 I) φ x ↔ is_pull_family I φ x) ∧ (is_pull_family I φ x → base_to_add_hom (saturation_2 I) φ x = base_to_add_hom I φ x)) ∧
  (∀ f, (∀ (k : Type) [Field k] (φ : A →+* k) x, is_pull_family I φ x → eval₂ φ x f = 0) → ∀ l, ∃ e : ℕ, (X l * f) ^ e ∈ I) ∧
  (∀ n a b e γ, exists_good_kahler_form n a b e (saturation_2 I) γ ↔ exists_good_kahler_form n a b e I γ) ∧
  (∀ (B : Type) [CommRing B] (ψ : A →+* B), (saturation_2 I).map (map ψ) ≤ saturation_2 (I.map (map ψ)) ∧
    (∀ (k : Type) [Field k] (φ : B →+* k) x, (is_pull_family (I.map (map ψ)) φ x ↔ is_pull_family I (φ.comp ψ) x) ∧
      (is_pull_family I (φ.comp ψ) x → base_to_add_hom (I.map (map ψ)) φ x = base_to_add_hom I (φ.comp ψ) x)) ∧
    (∀ n a b e γ, exists_good_kahler_form n a b e I γ → exists_good_kahler_form n a b e (I.map (map ψ)) fun l S => map ψ (γ l S)) ∧
    (has_rational_expansion I → has_rational_expansion (I.map (map ψ))) ∧ ∀ n d a b, entropy_axioms_full n d a b I → entropy_axioms_full n d a b (saturation_2 (I.map (map ψ))))

def graded_system_axioms : Prop := ∀ (N : ℕ) (A J : Type) [CommRing A] [Fintype J] (G : J → exponential_map_posdef N A),
  (∀ (k : Type) [Field k] (φ : A →+* k) x, (is_pull_family (gen G) φ x ↔ x ≠ 0 ∧ ∀ j, eval₂ φ x (G j) = 0) ∧ (is_pull_family (gen G) φ x →
    (∀ w, w ∈ base_to_add_hom (gen G) φ x ↔ ∀ j, ∑ i, eval₂ φ x (pderiv i (G j)) * w i = 0) ∧
    ∀ (n : ℕ) (w : Fin (n + 1) → Fin N → k), matrix_submodule_retraction (gen G) φ x w → n + 1 ≤ N ∧
      (∃ (ι : Fin (N - (n + 1)) → J) (κ : _), eval₂ φ x (det_update_col_def G ι κ) ≠ 0) ∧
      ∀ (ι : Fin (N - (n + 1) + 1) → J) (κ : _), eval₂ φ x (det_update_col_def G ι κ) = 0)) ∧
  (∀ d : J → ℕ, (∀ j, (G j).IsHomogeneous (d j)) → (∀ f ∈ gen G, ∀ k, homogeneousComponent k f ∈ gen G) ∧
    (∀ f ∈ saturation_2 (gen G), ∀ k, homogeneousComponent k f ∈ saturation_2 (gen G)) ∧ ∀ f ∈ gen G, ∀ k, f.IsHomogeneous k →
      ∃ q : J → exponential_map_posdef N A, (∀ j, (q j).IsHomogeneous (k - d j) ∧ (k < d j → q j = 0)) ∧ f = ∑ j, q j * G j) ∧
  (∀ d c, (∀ j, (G j).IsHomogeneous d) → ∀ (ι : Fin c → J) κ, (det_update_col_def G ι κ).IsHomogeneous (c * (d - 1))) ∧
  ∀ (B : Type) [CommRing B] (ψ : A →+* B), gen (span_2 ψ G) = (gen G).map (map ψ) ∧
    (∀ c (ι : Fin c → J) κ, det_update_col_def (span_2 ψ G) ι κ = map ψ (det_update_col_def G ι κ)) ∧
    (∀ c, (frobenius_energy_measure c G → frobenius_energy_measure c (span_2 ψ G)) ∧ (strong_effective_nullstellensatz_c c G → strong_effective_nullstellensatz_c c (span_2 ψ G))) ∧
    ∀ n d a b, homogeneous_effective_property n d a b G → homogeneous_effective_property n d a b (span_2 ψ G)

def field_extension_ideal_axioms : Prop := ∀ (N : ℕ) (K L : Type) [Field K] [Field L] [Algebra K L] (I : Ideal (exponential_map_posdef N K)),
  (I.map (map (algebraMap K L))).comap (map (algebraMap K L)) = I ∧
  saturation_2 (I.map (map (algebraMap K L))) = (saturation_2 I).map (map (algebraMap K L)) ∧
  ∀ (ι κ : Type) [Fintype ι] (M : κ → ι → exponential_map_posdef N K) (g : ι → exponential_map_posdef N L) (π : L →ₗ[K] K),
    (∀ j, ∑ i, map (algebraMap K L) (M j i) * g i ∈ I.map (map (algebraMap K L))) →
      ∃ g' : ι → exponential_map_posdef N K, (∀ i α, (g' i).coeff α = π ((g i).coeff α)) ∧ ∀ j, ∑ i, M j i * g' i ∈ I

def gl_action_axioms : Prop := ∀ (N : ℕ) (A : Type) [CommRing A] (I : Ideal (exponential_map_posdef N A)) (g : GL (Fin N) A), move 1 I = I ∧
  (∀ f, subst g.val f ∈ move g I ↔ f ∈ I) ∧ (∀ h, move h (move g I) = move (g * h) I) ∧
  saturation_2 (move g I) = move g (saturation_2 I) ∧ (∀ (J : Type) (G : J → exponential_map_posdef N A), gen (fun j => subst g.val (G j)) = move g (gen G)) ∧
  (∀ (B : Type) [CommRing B] (ψ : A →+* B), (move g I).map (map ψ) = move (Matrix.GeneralLinearGroup.map ψ g) (I.map (map ψ))) ∧
  (∀ (k : Type) [Field k] (φ : A →+* k) x, (is_pull_family (move g I) φ x ↔ is_pull_family I φ ((g.val.map φ).mulVec x)) ∧
    ∀ w, w ∈ base_to_add_hom (move g I) φ x ↔ (g.val.map φ).mulVec w ∈ base_to_add_hom I φ ((g.val.map φ).mulVec x)) ∧
  (has_rational_expansion I → has_rational_expansion (move g I)) ∧ (saturation_2 I = I → linear_generation_condition I → linear_generation_condition (move g I))

def gl_action_preserves_val_axioms : Prop := ∀ (N n a b : ℕ) (A : Type) [CommRing A] (I : Ideal (exponential_map_posdef N A)) (g : GL (Fin N) A),
  (∀ e γ, exists_good_kahler_form n a b e I γ → ∃ e' γ', exists_good_kahler_form n a b e' (move g I) γ' ∧
    ∀ (k : Type) [Field k] (φ : A →+* k) x (w : Fin (n + 1) → Fin N → k) c,
      Val e γ φ ((g.val.map φ).mulVec x) (fun i => (g.val.map φ).mulVec (w i)) c → Val e' γ' φ x w c) ∧
  ∀ d, entropy_axioms_full n d a b I → entropy_axioms_full n d a b (move g I)

def gl_action_preserves_conditions : Prop := ∀ (N c : ℕ) (A J J' : Type) [CommRing A] [Fintype J] [Fintype J'] (G : J → exponential_map_posdef N A)
  (G' : J' → exponential_map_posdef N A) (g : GL (Fin N) A), gen G' = move g (gen G) →
    (frobenius_energy_measure c G → frobenius_energy_measure c G') ∧ (strong_effective_nullstellensatz_c c G → strong_effective_nullstellensatz_c c G')

def cramer_rule_determinant : Prop := ∀ (N c : ℕ) (A : Type) [CommRing A] (G : Fin c → exponential_map_posdef N A) (κ : Fin c → Fin N) (j : Fin N),
  (∀ f, extended_jacobian_entry G κ j f = ∑ i, pderiv i f * extended_jacobian_entry G κ j (X i)) ∧ (∀ i, extended_jacobian_entry G κ j (G i) = 0) ∧
  (∀ i, i ∉ Set.range κ → extended_jacobian_entry G κ j (X i) = if i = j then det_update_col_def G id κ else 0) ∧
  (∀ d, (∀ i, (G i).IsHomogeneous d) → ∀ i, (extended_jacobian_entry G κ j (X i)).IsHomogeneous (c * (d - 1))) ∧
  ∀ (B : Type) [CommRing B] (ψ : A →+* B) f, extended_jacobian_entry (span_2 ψ G) κ j (map ψ f) = map ψ (extended_jacobian_entry G κ j f)

def combinatorial_structure_probabilistic_independence_bounds_2 : Prop := ∀ (N c : ℕ) (k : Type) [Field k] (G : Fin c → exponential_map_posdef N k) (κ : Fin c → Fin N) (x : Fin N → k),
  (∀ i, eval x (G i) = 0) → eval x (det_update_col_def G id κ) ≠ 0 →
  (∀ (f : exponential_map_posdef N k) (r : ℕ), ∃ q : exponential_map_posdef N k, (∀ α ∈ q.support, α.degree < r ∧ ∀ i, α (κ i) = 0) ∧
    f - aeval (fun i => X i - C (x i)) q ∈ gen G ⊔ RingHom.ker (eval x) ^ r) ∧
  ∀ (I : Ideal (exponential_map_posdef N k)) f, (∀ r : ℕ, f ∈ I ⊔ RingHom.ker (eval x) ^ r) → ∃ h, eval x h ≠ 0 ∧ h * f ∈ I

def prime_ideal_existence_ideal_saturation_main_theorems : Prop := ∀ (N c : ℕ) (k : Type) [Field k] (G : Fin c → exponential_map_posdef N k) (κ : Fin c → Fin N) (x : Fin N → k),
  (∀ i, eval x (G i) = 0) → eval x (det_update_col_def G id κ) ≠ 0 →
    ∃ P : Ideal (exponential_map_posdef N k), P.IsPrime ∧ ∀ f, f ∈ P ↔ ∃ h, eval x h ≠ 0 ∧ h * f ∈ gen G

def finite_place_integrality : Prop := ∀ (N c : ℕ) (k J : Type) [Field k] [Fintype J] (G : J → exponential_map_posdef N k), strong_effective_nullstellensatz_c c G → ∀ f,
  (∀ (K : Type) [Field K] [IsAlgClosed K] (φ : k →+* K), (∀ x, is_pull_family (gen G) φ x → eval₂ φ x f = 0) → truncation_cone_approximation (gen G) f)

def is_denominator : Prop := ∀ (N c : ℕ) (k J : Type) [Field k] [CharZero k] [Fintype J] (G : J → exponential_map_posdef N k), frobenius_energy_measure c G →
  (∀ (ι : Fin (c + 1) → J) κ, truncation_cone_approximation (gen G) (det_update_col_def G ι κ)) → strong_effective_nullstellensatz_c c G

def characterization_ideal_saturation_main_theorems : Prop := ∀ (N n a b e : ℕ) (A J : Type) [CommRing A] [Fintype J] (G : J → exponential_map_posdef N A) (γ : atom_collection N n a A),
  strong_effective_nullstellensatz_c (N - (n + 1)) G → n + 1 ≤ N → (∀ l S, (γ l S).IsHomogeneous (e + a * (n + 1) + b)) →
    (exists_good_kahler_form n a b e (gen G) γ ↔ ∀ (k : Type) [Field k] (φ : A →+* k) x, is_pull_family (gen G) φ x →
      (∃ l S, eval₂ φ x (γ l S) ≠ 0) ∧
        ∀ (ι : Fin (N - (n + 1)) → J) κ μ l l' S S', eval₂ φ x (rel e γ (G ∘ ι) κ μ l l' S S') = 0)

def empty_specialization_lifting : Prop := ∀ (N : ℕ) (A J L : Type) [CommRing A] [Fintype J] [Field L] (G : J → exponential_map_posdef N A) (d : J → ℕ)
  (φ : A →+* L), (∀ j, (G j).IsHomogeneous (d j)) → (∀ (k : Type) [Field k] (ψ : L →+* k) x, ¬ is_pull_family (gen G) (ψ.comp φ) x) →
    ∃ (u : A) (e : ℕ), φ u ≠ 0 ∧ ∀ l : Fin N, (C u : exponential_map_posdef N A) * (X l : exponential_map_posdef N A) ^ e ∈ gen G

def flatness_lift_property : Prop := ∀ (N : ℕ) (A J ι κ : Type) [CommRing A] [IsDomain A] [Fintype J] [Fintype ι] [Fintype κ]
  (G : J → exponential_map_posdef N A) (d : J → ℕ) (M : κ → ι → exponential_map_posdef N A) (r : ι → ℕ), (∀ j, (G j).IsHomogeneous (d j)) →
  ∃ (q : ℕ) (z : Fin q → ι → exponential_map_posdef N A), (∀ t, (∀ i, (z t i).IsHomogeneous (r i)) ∧ ∀ j, ∑ i, M j i * z t i ∈ gen G) ∧
    local_holds_globally A fun L _ φ => ∀ g : ι → exponential_map_posdef N L, (∀ i, (g i).IsHomogeneous (r i)) →
      (∀ j, ∑ i, map φ (M j i) * g i ∈ gen (span_2 φ G)) → ∃ c : Fin q → L, ∀ i, g i = ∑ t, C (c t) * map φ (z t i)

def independent_pair_structure : Prop := ∀ (N : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [Field E] [Algebra A E] [IsFractionRing A E]
  [Fintype J] (G : J → exponential_map_posdef N A) (d : J → ℕ), (∀ j, (G j).IsHomogeneous (d j)) →
    local_holds_globally A fun _ _ φ => ∀ k, homogeneous_component_dim (gen (span_2 φ G)) k = homogeneous_component_dim (gen (span_2 (algebraMap A E) G)) k

def saturation_by_linear_form : Prop := ∀ (N : ℕ) (E J : Type) [Field E] [CharZero E] [Fintype J] (G : J → exponential_map_posdef N E) (d : J → ℕ),
  (∀ j, (G j).IsHomogeneous (d j)) → ∃ (l : Fin N → ℤ) (e : ℕ), ∀ k ≥ e, ∀ f : exponential_map_posdef N E, f.IsHomogeneous k →
    (∑ i, C (l i : E) * X i) * f ∈ gen G → f ∈ gen G

def uniform_degree_saturation {N : ℕ} {L : Type} [Field L] (e₀ : ℕ) (I : Ideal (exponential_map_posdef N L)) : Prop := ∀ k ≥ e₀,
  (∀ f : exponential_map_posdef N L, f.IsHomogeneous k → truncation_cone_approximation I f → f ∈ I) ∧ ∀ (e : ℕ) (g : Fin N → exponential_map_posdef N L),
    (∀ l, (g l).IsHomogeneous (e + k)) → (∀ l l', truncation_cone_approximation I (X l' ^ e * g l - X l ^ e * g l')) →
      ∃ f : exponential_map_posdef N L, f.IsHomogeneous k ∧ ∀ l, truncation_cone_approximation I (g l - X l ^ e * f)

def linear_form_saturation_implies_uniform_ideal_saturation_main_theorems_3 : Prop := ∀ (N e : ℕ) (L : Type) [Field L] (I : Ideal (exponential_map_posdef N L)) (l l' : exponential_map_posdef N L), l.IsHomogeneous 1 →
  l'.IsHomogeneous 1 → (∀ f ∈ I, ∀ k, homogeneousComponent k f ∈ I) →
  (∀ k ≥ e, ∀ f : exponential_map_posdef N L, f.IsHomogeneous k → (l * f ∈ I → f ∈ I) ∧
    (l' * f ∈ I ⊔ Ideal.span {l} → f ∈ I ⊔ Ideal.span {l})) → uniform_degree_saturation e I

def is_regular_at_valuation_homogeneous_polynomials_3 : Prop := ∀ (N : ℕ) (A J : Type) [CommRing A] [IsDomain A] [CharZero A] [Fintype J] (G : J → exponential_map_posdef N A) (d : J → ℕ),
  (∀ j, (G j).IsHomogeneous (d j)) → ∃ e₀, local_holds_globally A fun _ _ φ => uniform_degree_saturation e₀ (gen (span_2 φ G))

def property_base_change_ideal_saturation_main_theorems_2 : Prop := ∀ (N n d a b : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Fintype J] (G : J → exponential_map_posdef N A), (∀ j, (G j).IsHomogeneous d) →
    local_holds_globally A fun _ _ φ => homogeneous_effective_property n d a b (span_2 φ G) → homogeneous_effective_property n d a b (span_2 (algebraMap A E) G)

def property_base_change_ideal_saturation_main_theorems_3 : Prop := ∀ (N c d : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Fintype J] (G : J → exponential_map_posdef N A), (∀ j, (G j).IsHomogeneous d) →
    local_holds_globally A fun _ _ φ => strong_effective_nullstellensatz_c c (span_2 φ G) → strong_effective_nullstellensatz_c c (span_2 (algebraMap A E) G)

def property_base_change_ideal_saturation_main_theorems_4 : Prop := ∀ (N n d a b : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Fintype J] (G : J → exponential_map_posdef N A), (∀ j, (G j).IsHomogeneous d) →
    local_holds_globally A fun _ _ φ => full_structural_property n d a b (span_2 φ G) → full_structural_property n d a b (span_2 (algebraMap A E) G)

def property_field_invariance : Prop := ∀ (N n d a b : ℕ) (K J : Type) [Field K] [Fintype J] (G : J → exponential_map_posdef N K), full_structural_property n d a b G →
  (∀ (L : Type) [Field L] (φ : K →+* L), full_structural_property n d a b (span_2 φ G)) ∧ ∀ (G' : J → exponential_map_posdef N K) (g : GL (Fin N) K),
    Submodule.span K (Set.range G') = Submodule.span K (Set.range fun j => subst g.val (G j)) → full_structural_property n d a b G'

def property_finite_descent_ideal_saturation_main_theorems_2 : Prop := ∀ (N n d a b : ℕ) (E J : Type) [Field E] [Fintype J] (G₀ : J → exponential_map_posdef N E), homogeneous_effective_property n d a b G₀ →
  ∃ T : Set E, T.Finite ∧ ∀ (A : Type) [CommRing A] (ι : A →+* E) (G : J → exponential_map_posdef N A), Function.Injective ι →
    T ⊆ Set.range ι → span_2 ι G = G₀ → homogeneous_effective_property n d a b G

def property_finite_descent_ideal_saturation_main_theorems_3 : Prop := ∀ (N : ℕ) (E J : Type) [Field E] [Fintype J] (G₀ : J → exponential_map_posdef N E), has_rational_expansion (gen G₀) →
  ∃ T : Set E, T.Finite ∧ ∀ (A : Type) [CommRing A] (ι : A →+* E) (G : J → exponential_map_posdef N A), Function.Injective ι →
    T ⊆ Set.range ι → span_2 ι G = G₀ → has_rational_expansion (gen G)

def linear_independence_descent : Prop := ∀ (N d p : ℕ) (E J : Type) [Field E] [CharZero E] [Fintype J] (G₀ : J → exponential_map_posdef N E)
  (poly_family : Fin p → J → exponential_map_posdef N E), (∀ j, (G₀ j).IsHomogeneous d ∧ ∀ i, (poly_family i j).IsHomogeneous d) →
  (∀ v : Fin p → E, schanuel_constants G₀ (∑ i, v i • poly_family i) → v = 0) →
  ∃ T : Set E, T.Finite ∧ ∀ (A : Type) [CommRing A] (ι : A →+* E) (G : J → exponential_map_posdef N A) (ξ : Fin p → J → exponential_map_posdef N A),
    Function.Injective ι → T ⊆ Set.range ι → span_2 ι G = G₀ → (∀ i, span_2 ι (ξ i) = poly_family i) →
      ∀ (L : Type) [Field L] (φ : A →+* L) (v : Fin p → L), schanuel_constants (span_2 φ G) (∑ i, v i • span_2 φ (ξ i)) → v = 0

def ideal_characterization_by_property : Prop := ∀ (N n d a b : ℕ) (K J : Type) [Field K] [CharZero K] [Fintype J] (I : Ideal (exponential_map_posdef N K))
  (G : J → exponential_map_posdef N K), entropy_axioms_full n d a b I → linear_generation_condition I →
  (∀ f, f ∈ Submodule.span K (Set.range G) ↔ f ∈ I ∧ f.IsHomogeneous d) → full_structural_property n d a b G ∧ saturation_2 (gen G) = I

def refined_local_solution_data : Prop := ∀ (N c : ℕ) (G : Fin c → hermitian_complex_structure N) (κ : Fin c → Fin N) (x : Fin N → ℂ), (∀ i, eval x (G i) = 0) →
  eval x (det_update_col_def G id κ) ≠ 0 → ∃ σ : (Fin N → ℂ) → Fin N → ℂ, AnalyticAt ℂ σ x ∧ ∀ᶠ y in 𝓝 x,
    (∀ i, eval (σ y) (G i) = 0) ∧ (∀ i, i ∉ Set.range κ → σ y i = y i) ∧ ((∀ i, eval y (G i) = 0) → σ y = y)

def is_integral_multiple : Prop := ∀ (N c : ℕ) (G : Fin c → hermitian_complex_structure N) (κ : Fin c → Fin N) (x : Fin N → ℂ) (f g : hermitian_complex_structure N)
  (y : (Fin N → ℂ) → ℂ), (∀ i, eval x (G i) = 0) → eval x (det_update_col_def G id κ) ≠ 0 → AnalyticAt ℂ y x →
  (∀ᶠ z in 𝓝 x, (∀ i, eval z (G i) = 0) → eval z f = eval z g * y z) →
    ∃ u f' : hermitian_complex_structure N, eval x u ≠ 0 ∧ u * f - f' * g ∈ gen G

def prime_ideal_division_property : Prop := ∀ (N : ℕ) (P : Ideal (hermitian_complex_structure N)) (u : hermitian_complex_structure N) (y : (Fin N → ℂ) → ℂ) (B : ℝ) (k : ℕ), P.IsPrime →
  u ∉ P → analytic_on_subset_ideal_saturation_main_theorems {x | (∀ f ∈ P, eval x f = 0) ∧ eval x u ≠ 0} y →
  (∀ x, (∀ f ∈ P, eval x f = 0) → eval x u ≠ 0 → ‖y x‖ ≤ B * (1 + ‖x‖) ^ k) →
    ∃ f g : hermitian_complex_structure N, g ∉ P ∧ ∀ x, (∀ f ∈ P, eval x f = 0) → eval x f = eval x g * y x

def local_division_on_variety : Prop := ∀ (N c k : ℕ) (J : Type) [Fintype J] (G : J → hermitian_complex_structure N) (y : (Fin N → ℂ) → ℂ) (B : ℝ),
  strong_effective_nullstellensatz_c c G → analytic_on_subset_ideal_saturation_main_theorems (span_set G) y → (∀ x ∈ span_set G, ‖y x‖ ≤ B * (1 + ‖x‖) ^ k) → ∀ x ∈ span_set G,
    ∃ u f : hermitian_complex_structure N, eval x u ≠ 0 ∧ ∀ z ∈ span_set G, eval z f = eval z u * y z

def homogeneous_euler_vector_field : Prop := ∀ (N c d : ℕ) (J : Type) [Fintype J] (G ξ : J → hermitian_complex_structure N) (Y : Fin N → (Fin N → ℂ) → ℂ),
  (∀ j, (G j).IsHomogeneous d) → strong_effective_nullstellensatz_c c G → (∀ i, analytic_on_subset_ideal_saturation_main_theorems (span_set G) (Y i)) →
  (∀ x ∈ span_set G, (∀ i (t : ℂ), t ≠ 0 → Y i (t • x) = t * Y i x) ∧
    ∀ j, ∑ i, eval x (pderiv i (G j)) * Y i x = eval x (ξ j)) → schanuel_constants G ξ

end ideal_saturation_main_theorems
