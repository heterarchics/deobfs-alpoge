module

public import Proofs.galois_l_function_property
public import Proofs.induced_character_orthogonality_2
public import Proofs.hecke_character_lseries_2
public import Proofs.artin_from_hecke
public import Proofs.dirichlet_series_analytic_data
public import Proofs.sieve_density_frobenius
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

namespace spectral_character_approximation

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

def prime_ideal_frobenius_condition_set (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) : Set (Ideal (𝓞 L) × Gal(L/K)) :=
  {x | x.1.IsPrime ∧ x.1.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧
    ∀ y : 𝓞 L, x.2 • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ x.1}

def averaged_galois_character_sum (φ : Gal(L/K) → ℂ) (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) : ℂ :=
  (∑ᶠ x ∈ prime_ideal_frobenius_condition_set (L := L) v j, φ x.2) / ((prime_ideal_frobenius_condition_set (L := L) v j).ncard : ℂ)

def height_one_spectrum_term (φ : Gal(L/K) → ℂ) (s : ℂ) (vj : HeightOneSpectrum (𝓞 K) × ℕ) : ℂ :=
  averaged_galois_character_sum φ vj.1 (vj.2 + 1) * (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s)) /
    ((vj.2 : ℂ) + 1)

def L_function_series (φ : Gal(L/K) → ℂ) (s : ℂ) : ℂ :=
  ∑' vj, height_one_spectrum_term φ s vj

def rep_character_value {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Gal(L/K) V)
    (g : Gal(L/K)) : ℂ :=
  LinearMap.trace ℂ V (ρ g)

variable (K L) in
def decomposition_subgroup : Subgroup Gal(L/ℚ) where
  carrier := {σ | ∀ x : K, σ (algebraMap K L x) = algebraMap K L x}
  mul_mem' {a b} ha hb x := by
    change a (b (algebraMap K L x)) = _
    rw [hb x, ha x]
  one_mem' x := rfl
  inv_mem' {a} ha x := by
    change a.symm (algebraMap K L x) = _
    conv_lhs => rw [← ha x]
    exact a.symm_apply_apply _

def elem_of_decomposition_subgroup (h : decomposition_subgroup K L) : Gal(L/K) :=
  AlgEquiv.ofRingEquiv (f := (h : Gal(L/ℚ)).toRingEquiv) h.2

def decomposition_to_galois_hom : decomposition_subgroup K L →* Gal(L/K) where
  toFun := elem_of_decomposition_subgroup
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

def restrict_character_to_decomposition (ψ : Gal(L/K) →* ℂˣ) : decomposition_subgroup K L →* ℂˣ :=
  ψ.comp decomposition_to_galois_hom

open scoped Classical in
def is_arith_frob_condition [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (c : HeckeCharacter K) : Prop :=
  ∀ (Q : Ideal (𝓞 L)) [Q.IsMaximal] (σ : Gal(L/K)), IsArithFrobAt (𝓞 K) σ Q →
    c.toFun (Q.under (𝓞 K)) = if ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 then (ψ σ : ℂ) else 0

def is_real_place_condition (ψ : Gal(L/K) →* ℂˣ) (c : HeckeCharacter K) : Prop :=
  ∀ (v : {v : InfinitePlace K // v.IsReal}) (φ : L →+* ℂ) (τ : Gal(L/K)),
    φ.comp (algebraMap K L) = v.1.embedding → ComplexEmbedding.IsConj φ τ →
      (v ∈ c.real_infinite_places ↔ ψ τ ≠ 1)

def phi_eval_on_decomposition (φ : Gal(L/K) → ℂ) (h : decomposition_subgroup K L) : ℂ :=
  φ (elem_of_decomposition_subgroup h)

def dedekind_zeta_series [IsGalois ℚ L] (σ : Gal(L/ℚ)) (s : ℂ) : ℂ :=
  ∑' pj, dirichlet_series_prime_term (additive_combinatorics_sieve.arith_frob_density L) σ s pj

end

end spectral_character_approximation
