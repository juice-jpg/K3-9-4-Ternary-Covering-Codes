import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck011OKc1584 : Span terminate 1584 1608:=spanProof terminate 1584 24 (by decide +kernel)
theorem OysterDeck011OKc1608 : Span terminate 1608 1632:=spanProof terminate 1608 24 (by decide +kernel)
theorem OysterDeck011OKc1632 : Span terminate 1632 1656:=spanProof terminate 1632 24 (by decide +kernel)
theorem OysterDeck011OKc1656 : Span terminate 1656 1680:=spanProof terminate 1656 24 (by decide +kernel)
theorem OysterDeck011OKc1680 : Span terminate 1680 1704:=spanProof terminate 1680 24 (by decide +kernel)
theorem OysterDeck011OKc1704 : Span terminate 1704 1728:=spanProof terminate 1704 24 (by decide +kernel)
theorem OysterDeck011OK : Span terminate 1584 1728:=(spanJoin (spanJoin OysterDeck011OKc1584 (spanJoin OysterDeck011OKc1608 OysterDeck011OKc1632)) (spanJoin OysterDeck011OKc1656 (spanJoin OysterDeck011OKc1680 OysterDeck011OKc1704)))
end K3.Oyster
