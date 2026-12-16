import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck046OKc6624 : Span terminate 6624 6648:=spanProof terminate 6624 24 (by decide +kernel)
theorem OysterDeck046OKc6648 : Span terminate 6648 6672:=spanProof terminate 6648 24 (by decide +kernel)
theorem OysterDeck046OKc6672 : Span terminate 6672 6696:=spanProof terminate 6672 24 (by decide +kernel)
theorem OysterDeck046OKc6696 : Span terminate 6696 6720:=spanProof terminate 6696 24 (by decide +kernel)
theorem OysterDeck046OKc6720 : Span terminate 6720 6744:=spanProof terminate 6720 24 (by decide +kernel)
theorem OysterDeck046OKc6744 : Span terminate 6744 6768:=spanProof terminate 6744 24 (by decide +kernel)
theorem OysterDeck046OK : Span terminate 6624 6768:=(spanJoin (spanJoin OysterDeck046OKc6624 (spanJoin OysterDeck046OKc6648 OysterDeck046OKc6672)) (spanJoin OysterDeck046OKc6696 (spanJoin OysterDeck046OKc6720 OysterDeck046OKc6744)))
end K3.Oyster
